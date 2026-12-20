import LightFinite

/-! The usual row-by-column definition and the final theorem for all arrays. -/
open Neighborhood
namespace Light
variable {k v N : Nat}

def PairCoverage (A : Fin N → Fin k → Fin v) : Prop :=
  ∀ i j : Fin k, i ≠ j → ∀ a b : Fin v, ∃ r, A r i=a ∧ A r j=b

def block (i : Fin k) (a : Fin v) : Fin (k*v) :=
  ⟨a.val+v*i.val,by
    have t := Nat.mul_le_mul_left v (show i.val+1 ≤ k from i.isLt)
    rw [Nat.mul_succ,Nat.mul_comm v k] at t
    omega⟩

def groupOf (hv : 0<v) (x : Fin (k*v)) : Fin k :=
  ⟨x.val/v,(Nat.div_lt_iff_lt_mul hv).mpr x.isLt⟩
def symbolOf (hv : 0<v) (x : Fin (k*v)) : Fin v :=
  ⟨x.val%v,Nat.mod_lt _ hv⟩

theorem unpack (hv : 0<v) (x : Fin (k*v)) :
    block (groupOf hv x) (symbolOf hv x) = x :=
  Fin.ext (Nat.mod_add_div x.val v)

theorem pack_group (hv : 0<v) (i : Fin k) (a : Fin v) :
    groupOf hv (block i a) = i := by
  apply Fin.ext
  change (a.val+v*i.val)/v = i.val
  rw [Nat.add_mul_div_left _ _ hv,Nat.div_eq_of_lt a.isLt,Nat.zero_add]

theorem pack_symbol (hv : 0<v) (i : Fin k) (a : Fin v) :
    symbolOf hv (block i a) = a := by
  apply Fin.ext
  change (a.val+v*i.val)%v = a.val
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.isLt]

theorem group_total (hv : 0<v) (i : Fin k) (f : Fin (k*v) → Nat) :
    S (k*v) (fun x => if groupOf hv x=i then f x else 0) =
    S v (fun a => f (block i a)) := by
  have h : ∀ x, (if groupOf hv x=i then f x else 0) =
      S v (fun a => if block i a=x then f x else 0) := by
    intro x
    by_cases hx : groupOf hv x=i
    · rw [if_pos hx]
      have he : ∀ a, block i a=x ↔ symbolOf hv x=a := by
        intro a
        constructor
        · intro h
          rw [← h,pack_symbol]
        · intro h
          rw [← h,← hx,unpack]
      simp only [he]
      exact (oneIndex (symbolOf hv x) (fun _ => f x)).symm
    · rw [if_neg hx]
      have he : ∀ a, block i a≠x := fun a h => hx (by rw [← h,pack_group])
      simp [he,const]
  rw [eqS h,swap]
  exact eqS fun a => oneIndex (block i a) f

def incidence (hv : 0<v) (A : Fin N → Fin k → Fin v) (r : Fin N) (x : Fin (k*v)) :=
  if A r (groupOf hv x) = symbolOf hv x then 1 else 0

def asCover (hv : 0<v) (A : Fin N → Fin (v+2) → Fin v)
    (h : PairCoverage A) : Cover N ((v+2)*v) v where
  B := incidence hv A
  group := groupOf hv
  blocks := rfl
  bin := by intro r x; unfold incidence; split <;> decide
  alphabet := by
    intro i
    rw [group_total hv i (fun _ => 1),const,Nat.mul_one]
  word := by
    intro r i
    rw [group_total hv i (incidence hv A r)]
    simp only [incidence,pack_group,pack_symbol]
    exact oneIndex (A r i) (fun _ => 1)
  covers := by
    intro x y hxy
    obtain ⟨r,hr,hs⟩ := h _ _ hxy (symbolOf hv x) (symbolOf hv y)
    apply Nat.le_trans _ (term_le (fun s => incidence hv A s x*incidence hv A s y) r)
    simp [incidence,hr,hs]

/-- All strength-two covering arrays with v+2 columns, including duplicate
    rows and unbalanced symbols. The two sides are the cubes after scaling
    by 10^13, with (v^(2/3))³ written as v². -/
theorem array_excess (A : Fin N → Fin (v+2) → Fin v) (h : PairCoverage A)
    (hv : 10^48 ≤ v) :
    cube 15874010520682 * (v*v) < cube (10^13 * (N-v*v)) := by
  have h0 : 0<v := Nat.lt_of_lt_of_le (by decide) hv
  have t := finite_bound (asCover h0 A h) hv
  rw [cube_mul]
  exact t

#print axioms array_excess
end Light


/-- The statement again with quantifiers and the conventional powers explicit. -/
theorem covering_array_bound {v N : Nat} (A : Fin N → Fin (v+2) → Fin v)
    (coverage : ∀ i j : Fin (v+2), i ≠ j → ∀ a b : Fin v, ∃ r, A r i=a ∧ A r j=b)
    (threshold : 10^48 ≤ v) :
    15874010520682^3 * v^2 < 10^39 * (N-v^2)^3 := by
  have h := Light.array_excess A coverage threshold
  have sq : v^2 = v*v := by simp [Nat.pow_succ]
  have cb : ∀ x : Nat, x^3 = Light.cube x := by
    intro x
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Light.cube,Nat.mul_assoc]
  rw [sq,cb,cb,← (show Light.cube (10^13)=10^39 by rfl), ← Light.cube_mul]
  exact h

#check covering_array_bound
#print axioms covering_array_bound
