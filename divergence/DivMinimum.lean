import DivMain

/-!
Minimum size and divergence. All statements are over natural numbers.
The final logarithmic bound uses an integer strictly above the real logarithm.
-/
namespace DivLean

def Feasible (v N : Nat) : Prop :=
  ∃ A : Fin N → Fin (v + 2) → Fin v, IsCoveringArray A

private def pack {n v : Nat} (i : Fin n) (x : Fin v) : Fin (n*v) :=
  ⟨x.val + i.val*v, by
    have hx := Nat.add_lt_add_right x.isLt (i.val*v)
    have hi := Nat.mul_le_mul_right v (show i.val + 1 ≤ n from i.isLt)
    rw [Nat.succ_mul, Nat.add_comm] at hi
    exact Nat.lt_of_lt_of_le hx hi⟩

private def first {n v : Nat} (r : Fin (n*v)) : Fin n :=
  ⟨r.val / v, div_lt_of_lt_mul_right r.isLt⟩

private def second {n v : Nat} (hv : 0 < v) (r : Fin (n*v)) : Fin v :=
  ⟨r.val % v, Nat.mod_lt _ hv⟩

private theorem unpack_first {n v : Nat} (i : Fin n) (x : Fin v) :
    first (pack i x) = i := by
  apply Fin.ext
  have hv : 0 < v := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
  exact (Nat.add_mul_div_right x.val i.val hv).trans (by rw [Nat.div_eq_of_lt x.isLt, Nat.zero_add])

private theorem unpack_second {n v : Nat} (hv : 0 < v) (i : Fin n) (x : Fin v) :
    second hv (pack i x) = x := by
  apply Fin.ext
  exact (Nat.add_mul_mod_self_right x.val i.val v).trans (Nat.mod_eq_of_lt x.isLt)

/-- Row (i,x,y) has x in column i and y elsewhere. -/
theorem some_height (v : Nat) : ∃ N, Feasible v N := by
  by_cases hv : 0 < v
  · let A : Fin ((v+2)*v*v) → Fin (v+2) → Fin v := fun r j =>
      if j = first (first r) then second hv (first r) else second hv r
    refine ⟨_, A, ?_⟩
    intro i j hij x y
    refine ⟨pack (pack i x) y, ?_⟩
    simp [A, unpack_first, unpack_second, Ne.symm hij]
  · refine ⟨0, fun r => Fin.elim0 r, ?_⟩
    intro i j _ x
    have := x.isLt
    omega

theorem least_height (v : Nat) :
    ∃ N, Feasible v N ∧ ∀ M, Feasible v M → N ≤ M := by
  obtain ⟨n,hn⟩ := some_height v
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    by_cases lower : ∃ m, m < n ∧ Feasible v m
    · obtain ⟨m,hm,hf⟩ := lower
      exact ih m hm hf
    · exact ⟨n,hn,fun m hm => Nat.le_of_not_gt (fun lt => lower ⟨m,lt,hm⟩)⟩

noncomputable def can (v : Nat) := Classical.choose (least_height v)
noncomputable def excess (v : Nat) := can v - v^2

theorem can_spec (v : Nat) :
    Feasible v (can v) ∧ ∀ N, Feasible v N → can v ≤ N :=
  Classical.choose_spec (least_height v)

theorem row_count (v : Nat) : can v = v^2 + excess v := by
  obtain ⟨A,ha⟩ := (can_spec v).1
  have hv : v^2 ≤ can v := by simpa [Nat.pow_succ] using v2_le_N A ha
  exact (Nat.add_sub_of_le hv).symm

theorem minimum_bound (v L : Nat) (hL : 1000 ≤ L) (hv : 2^(L^499) ≤ v) :
    L^3 * v^2 < (excess v)^3 := by
  obtain ⟨A,ha⟩ := (can_spec v).1
  have h := covering_array_divergence _ _ _ A ha hL hv
  have eq : (can v : Int) - (v : Int)^2 = (excess v : Int) := by
    rw [row_count v, Int.ofNat_add, cast_nat_pow]
    omega
  rw [eq] at h
  apply Int.ofNat_lt.mp
  simpa only [Int.ofNat_mul, cast_nat_pow] using h

/-- The normalized excess eventually exceeds every natural number. -/
theorem divergence (b : Nat) :
    ∃ V : Nat, ∀ v : Nat, V ≤ v → b^3 * v^2 < (excess v)^3 := by
  refine ⟨2^((b+1000)^499), ?_⟩
  intro v hv
  exact Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (nat_pow_le_pow_left (Nat.le_add_right b 1000) 3))
    (minimum_bound v (b+1000) (by omega) hv)

theorem round_up (r : Nat) (hr : 1000 ≤ r) : (r+1)^499 < r^500 := by
  have h := succ_pow_mul_le r 499 (by omega)
  have h' : (r + 2*499)*r^499 ≤ (2*r)*r^499 := Nat.mul_le_mul_right _ (by omega)
  have h'' : (r+1)^499 ≤ 2*r^499 := by
    apply nat_le_of_mul_le_mul_right (c := r) _ (by omega)
    exact Nat.le_trans (Nat.le_trans h h') (Nat.le_of_eq (by ac_rfl))
  rw [Nat.pow_succ r 499, Nat.mul_comm (r^499) r]
  exact Nat.lt_of_le_of_lt h'' (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega)))

/-- An integer witness strictly above (log₂ v)^(1/500) and strictly below
    the normalized excess. Parameterizing the cutoff avoids huge literals. -/
theorem log_witness (v k : Nat) (hk : 1000 ≤ k) (hv : 2^(k^500) ≤ v) :
    ∃ L : Nat, v < 2^(L^500) ∧ L^3 * v^2 < (excess v)^3 := by
  have hv0 : v ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hv)
  obtain ⟨r,lo,hi⟩ := exists_nat_root 500 (by decide) v.log2
  have kr : k ≤ r := by
    have h := (Nat.le_log2 hv0).mpr hv
    exact Nat.le_of_not_gt (fun lt => Nat.not_le_of_gt hi
      (Nat.le_trans (nat_pow_le_pow_left lt 500) h))
  have hr := Nat.le_trans hk kr
  refine ⟨r+1, Nat.lt_of_lt_of_le Nat.lt_log2_self (nat_pow_le_pow_right (by decide) hi), ?_⟩
  exact minimum_bound v (r+1) (by omega)
    ((Nat.le_log2 hv0).mp (Nat.le_trans (Nat.le_of_lt (round_up r hr)) lo))

#print axioms can_spec
#print axioms row_count
#print axioms minimum_bound
#print axioms divergence
#print axioms log_witness
end DivLean
