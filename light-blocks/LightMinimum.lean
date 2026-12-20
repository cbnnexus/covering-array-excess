import LightArray

/-!
The minimum array size and the asymptotic conclusion, in core Lean.
All comparisons are on natural numbers after cubing and clearing denominators.
-/
namespace LightMinimum

/-- Feasibility at the specified height and width v+2. -/
def feasible (v N : Nat) : Prop :=
  ∃ A : Fin N → Fin (v+2) → Fin v,
    ∀ i j : Fin (v+2), i ≠ j → ∀ a b : Fin v, ∃ r, A r i = a ∧ A r j = b

/-- Give each (i,a,b) a row with a at i and b everywhere else. -/
theorem feasible_some (v : Nat) : ∃ N, feasible v N := by
  by_cases hv : 0 < v
  · let A : Fin ((v+2)*v*v) → Fin (v+2) → Fin v := fun r j =>
      if j = Light.groupOf hv (Light.groupOf hv r)
      then Light.symbolOf hv (Light.groupOf hv r)
      else Light.symbolOf hv r
    refine ⟨_, A, ?_⟩
    intro i j hij a b
    refine ⟨Light.block (Light.block i a) b, ?_⟩
    simp [A, Light.pack_group, Light.pack_symbol, Ne.symm hij]
  · refine ⟨0, fun r => Fin.elim0 r, ?_⟩
    intro i j _ a
    have := a.isLt
    omega

theorem least_height (v : Nat) :
    ∃ N, feasible v N ∧ ∀ M, feasible v M → N ≤ M := by
  obtain ⟨n,hn⟩ := feasible_some v
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    by_cases lower : ∃ m, m < n ∧ feasible v m
    · obtain ⟨m,hm,hm'⟩ := lower
      exact ih m hm hm'
    · exact ⟨n,hn,fun m hm => Nat.le_of_not_gt (fun lt => lower ⟨m,lt,hm⟩)⟩

/-- CAN(2,v+2,v). -/
noncomputable def can (v : Nat) := Classical.choose (least_height v)

theorem can_spec (v : Nat) :
    feasible v (can v) ∧ ∀ N, feasible v N → can v ≤ N :=
  Classical.choose_spec (least_height v)

noncomputable def E (v : Nat) := can v - v^2

/-- No truncation in the subtraction defining E. -/
theorem row_count (v : Nat) : can v = v^2 + E v := by
  have h : v^2 ≤ can v := by
    by_cases hv : 0 < v
    · obtain ⟨A,ha⟩ := (can_spec v).1
      rw [show v^2 = v*v by simp [Nat.pow_succ]]
      exact Light.size_min (Light.asCover hv A ha)
    · rw [show v = 0 by omega]
      exact Nat.zero_le _
  exact (Nat.add_sub_of_le h).symm

/-- A rational witness strictly between cbrt(4)+10^-10 and E(v)/v^(2/3).
    The first comparison uses truncated subtraction. A positive cube on
    the right guarantees that the difference really is positive. -/
theorem strict_separation :
    ∃ a b : Nat, 0 < b ∧ 4*(10^10*b)^3 < (10^10*a-b)^3 ∧
      ∀ v : Nat, 10^48 ≤ v → a^3 * v^2 < b^3 * (E v)^3 := by
  refine ⟨15874010520682, 10^13, by decide, by decide, ?_⟩
  intro v hv
  obtain ⟨A,ha⟩ := (can_spec v).1
  exact covering_array_bound A ha hv

private theorem distribute (x y z : Nat) : (x-y)*z = x*z-y*z := by
  by_cases h : y ≤ x
  · have u := congrArg (fun n => n*z) (Nat.sub_add_cancel h)
    simp only [Nat.add_mul] at u
    exact (Nat.add_sub_cancel ((x-y)*z) (y*z)).symm.trans (congrArg (fun n => n-y*z) u)
  · have u := Nat.mul_le_mul_right z (Nat.le_of_not_ge h)
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h), Nat.zero_mul,
        Nat.sub_eq_zero_of_le u]

/-- Every nonnegative rational p/d strictly below cbrt(4)+10^-10
    is an eventual strict lower bound on E(v)/v^(2/3). For d>0 the
    left cube vanishes if p/d ≤ 10^-10, as required. -/
theorem liminf_bound (p d : Nat) (hd : 0 < d)
    (below : (10^10*p-d)^3 < 4*(10^10*d)^3) :
    ∃ V : Nat, ∀ v : Nat, V ≤ v → p^3 * v^2 < d^3 * (E v)^3 := by
  obtain ⟨a,b,hb,gap,tail⟩ := strict_separation
  have cmp : p*b < a*d := by
    have left := Nat.mul_lt_mul_of_pos_right below (Nat.pow_pos (n:=3) hb)
    have right := Nat.mul_lt_mul_of_pos_right gap (Nat.pow_pos (n:=3) hd)
    rw [Nat.mul_assoc 4, ← Nat.mul_pow, ← Nat.mul_pow, Nat.mul_assoc,
        Nat.mul_comm d b, ← Nat.mul_assoc] at left
    rw [Nat.mul_assoc 4, ← Nat.mul_pow, ← Nat.mul_pow] at right
    have h := Nat.lt_trans left right
    have t := Nat.lt_of_not_le (fun le => Nat.not_le_of_gt h (Nat.pow_le_pow_left le 3))
    rw [distribute, distribute, Nat.mul_assoc, Nat.mul_assoc,
        Nat.mul_comm d b] at t
    omega
  refine ⟨10^48, ?_⟩
  intro v hv
  have u := Nat.mul_le_mul_right (v^2) (Nat.pow_le_pow_left (Nat.le_of_lt cmp) 3)
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_comm (p^3), Nat.mul_comm (a^3),
      Nat.mul_assoc, Nat.mul_assoc] at u
  have w := Nat.mul_lt_mul_of_pos_left (tail v hv) (Nat.pow_pos (n:=3) hd)
  rw [Nat.mul_left_comm (d^3) (b^3)] at w
  exact (Nat.mul_lt_mul_left (Nat.pow_pos hb)).mp (Nat.lt_of_le_of_lt u w)

#check can_spec
#check row_count
#check strict_separation
#check liminf_bound
#print axioms can_spec
#print axioms row_count
#print axioms strict_separation
#print axioms liminf_bound
end LightMinimum
