module
/-!
# Lower bounds for strength-two covering arrays

Rows may be repeated. No balance condition is imposed. The last two statements
give a finite bound for v >= 134 and an asymptotic lower bound with coefficient
4/3, expressed using all smaller nonnegative rational numbers a/b.
-/
@[expose] public section
namespace CoveringArrayLowerBound

/-- Strength-2 covering array: an N x k array on v symbols in which every ordered pair
    of symbols appears in every pair of distinct columns. Repeated rows and arbitrary
    symbol frequencies are allowed. -/
def IsCoveringArray (N k v : Nat) (A : Fin N → Fin k → Fin v) : Prop :=
  ∀ (i j : Fin k), i ≠ j → ∀ (x y : Fin v), ∃ (r : Fin N), A r i = x ∧ A r j = y

section CoveringArrayCounts
variable {N k v : Nat} (A : Fin N → Fin k → Fin v)

theorem t1_poly (hCA : IsCoveringArray N k v A) (hk : 2 ≤ k) (hv : 1 ≤ v)
    {E Δ P : Nat} (hE : 1 ≤ E) (hN : N = v * v + E)
    (hΔ : Δ + (N - 1) = k * (v - 1)) (hΔpos : 1 ≤ Δ)
    (hP : P + k * (k - 1) * E = 2 * Δ * N) :
    8 * P ^ 3 ≤ 27 * Δ * k ^ 3 * (k - 1) * (v + E) ^ 2 * E ^ 3 := by sorry

theorem t1_nat (hCA : IsCoveringArray N k v A) (hk : 2 ≤ k) (hv : 1 ≤ v)
    {E Δ : Nat} (hN : N = v * v + E)
    (hΔ : Δ + (N - 1) = k * (v - 1)) (hΔpos : 1 ≤ Δ)
    {τ c : Nat} (hτ : 1 ≤ τ) (hc : c * c ≤ 8 * τ * (Δ + 2 * τ)) :
    (4 * τ + c) * (2 * Δ * N) ≤
      2 * Δ * (k * E * (v + E)) + (4 * τ + c) * (k * (k - 1) * (1 + τ) * E) := by sorry

end CoveringArrayCounts

theorem can_v_plus_2_ge_v23 {N v : Nat} {A : Fin N → Fin (v + 2) → Fin v}
    (hCA : IsCoveringArray N (v + 2) v A) (hv : 134 ≤ v) :
    v * v ≤ N ∧ v * v ≤ (N - v * v) ^ 3 := by sorry

theorem can_v_plus_2_liminf_four_thirds (a b : Nat) (hb : 0 < b) (hab : 3 * a < 4 * b) :
    ∃ v0 : Nat, ∀ v N : Nat, v0 ≤ v → ∀ A : Fin N → Fin (v + 2) → Fin v,
      IsCoveringArray N (v + 2) v A → v * v ≤ N ∧ a ^ 3 * v ^ 2 ≤ b ^ 3 * (N - v * v) ^ 3 := by sorry

end CoveringArrayLowerBound
