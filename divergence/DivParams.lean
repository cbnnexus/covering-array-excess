import DivClasses

/-!
Core Lean 4.9.0 end-to-end formalization of Proof.md — Module 1: DivParams.
Pure integer/natural parameter setup without real numbers, rationals, or logarithms.
Given `1000 ≤ L`, `2 ^ (L ^ 499) ≤ v`, and contradiction hypothesis `E^3 ≤ L^3 * v^2`
(where `E = N - v^2`), constructs `r : Nat` with `r^300 ≤ v < (r+1)^300`, sets
`q = r^100` and `Dstar = r^275`, and proves all clean numeric inequalities used in
Sections 1–4 of Proof.md.
-/
namespace DivLean
open DivCounting DivAveraging DivClasses
set_option maxHeartbeats 2000000

/-! ## Elementary Nat Power & Root Helpers -/

theorem nat_one_le_pow (n a : Nat) (ha : 1 ≤ a) : 1 ≤ a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_right (a ^ n) ha)

theorem nat_le_of_mul_le_mul_right {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hlt : b < a := by omega
    have hmul := Nat.mul_lt_mul_of_pos_right hlt hc
    omega

theorem nat_le_two_pow (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have h1 : 1 ≤ 2 ^ n := nat_one_le_pow n 2 (by decide)
    omega

theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul (nat_pow_le_pow_left h k) h

theorem nat_pow_le_pow_right {a : Nat} (ha : 1 ≤ a) {m n : Nat} (h : m ≤ n) :
    a ^ m ≤ a ^ n := by
  have hsub : n = m + (n - m) := (Nat.add_sub_of_le h).symm
  rw [hsub, Nat.pow_add]
  have h1 : 1 ≤ a ^ (n - m) := nat_one_le_pow _ _ ha
  exact Nat.le_trans (by simp) (Nat.mul_le_mul_left (a ^ m) h1)

theorem nat_pow_lt_pow_left {a b : Nat} (h : a < b) : ∀ k : Nat, 0 < k → a ^ k < b ^ k
  | 0, hk => by omega
  | 1, _ => by simpa using h
  | k + 2, _ => by
    rw [Nat.pow_succ, Nat.pow_succ]
    have hlt := nat_pow_lt_pow_left h (k + 1) (by omega)
    have hle : a ^ (k + 1) ≤ b ^ (k + 1) := Nat.le_of_lt hlt
    have hbpos : 0 < b ^ (k + 1) := Nat.pos_of_ne_zero (by
      have : 0 < b := by omega
      exact Nat.ne_of_gt (Nat.pow_pos this))
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a hle) (Nat.mul_lt_mul_of_pos_left h hbpos)

/-- Constructive existence of the floor `m`-th root `r` with `r^m ≤ v < (r+1)^m`. -/
theorem exists_nat_root (m : Nat) (hm : 0 < m) (v : Nat) :
    ∃ r : Nat, r ^ m ≤ v ∧ v < (r + 1) ^ m := by
  induction v with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · have : 0 ^ m = 0 := Nat.zero_pow hm
      omega
    · simp
  | succ v ih =>
    rcases ih with ⟨r, hle, hlt⟩
    by_cases hstep : (r + 1) ^ m ≤ v + 1
    · refine ⟨r + 1, hstep, ?_⟩
      have hgt : (r + 1) ^ m < (r + 1 + 1) ^ m := nat_pow_lt_pow_left (by omega) m hm
      omega
    · exact ⟨r, by omega, by omega⟩

/-- Elementary binomial bound: for `2*k ≤ r`, `(r + 1)^k * r ≤ (r + 2*k) * r^k`. -/
theorem succ_pow_mul_le (r : Nat) : ∀ k : Nat, 2 * k ≤ r →
    (r + 1) ^ k * r ≤ (r + 2 * k) * r ^ k
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := succ_pow_mul_le r k (by omega)
    rw [Nat.pow_succ, Nat.pow_succ]
    have h1 : (r + 1) ^ k * (r + 1) * r = (r + 1) * ((r + 1) ^ k * r) := by ac_rfl
    rw [h1]
    have h2 := Nat.mul_le_mul_left (r + 1) ih
    have h3 : (r + 1) * ((r + 2 * k) * r ^ k) = ((r + 1) * (r + 2 * k)) * r ^ k := by ac_rfl
    have h4 : (r + 1) * (r + 2 * k) ≤ (r + 2 * (k + 1)) * r := by
      have e1 : (r + 1) * (r + 2 * k) = r * r + r * (2 * k) + r + 2 * k := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have e2 : (r + 2 * (k + 1)) * r = r * r + r * (2 * k) + 2 * r := by
        rw [Nat.add_mul, Nat.mul_add, Nat.add_mul, Nat.mul_comm (2 * k) r]; omega
      omega
    have h5 := Nat.mul_le_mul_right (r ^ k) h4
    have h6 : (r + 2 * (k + 1)) * r * r ^ k = (r + 2 * (k + 1)) * (r ^ k * r) := by ac_rfl
    omega

theorem succ_pow300_le_two (r : Nat) (hr : 600 ≤ r) : (r + 1) ^ 300 ≤ 2 * r ^ 300 := by
  have h := succ_pow_mul_le r 300 (by omega)
  have h2 : (r + 2 * 300) * r ^ 300 ≤ (2 * r) * r ^ 300 :=
    Nat.mul_le_mul_right (r ^ 300) (by omega)
  have h3 : (r + 1) ^ 300 * r ≤ (2 * r ^ 300) * r := by
    have : (2 * r) * r ^ 300 = (2 * r ^ 300) * r := by ac_rfl
    omega
  exact nat_le_of_mul_le_mul_right h3 (by omega)

/-! ## Parameter Bundle for Contradiction Hypothesis -/

/-- Bundles `N, v, L` under the contradiction hypothesis `E^3 ≤ L^3 * v^2` together with
    the exact integer 300th-root witness `r` (`r^300 ≤ v < (r+1)^300`). -/
structure Params where
  N : Nat
  v : Nat
  L : Nat
  r : Nat
  hL : 1000 ≤ L
  hv_lb : 2 ^ (L ^ 499) ≤ v
  hv_le_N : v * v ≤ N
  hE_ub : ((N - v * v : Nat) : Int) ^ 3 ≤ (L : Int) ^ 3 * ((v : Int) ^ 2)
  hr_lo : r ^ 300 ≤ v
  hr_hi : v < (r + 1) ^ 300

namespace Params

def E (p : Params) : Nat := p.N - p.v * p.v
def k (p : Params) : Nat := p.v + 2
def q (p : Params) : Nat := p.r ^ 100
def Dstar (p : Params) : Nat := p.r ^ 275
def M (p : Params) : Nat := p.L ^ 2202 * p.q

theorem L_pos (p : Params) : 0 < p.L := by have := p.hL; omega

theorem L_pow_ge_one (p : Params) (m : Nat) : 1 ≤ p.L ^ m :=
  nat_one_le_pow m p.L p.L_pos

theorem L_pow_mono (p : Params) {m n : Nat} (h : m ≤ n) : p.L ^ m ≤ p.L ^ n :=
  nat_pow_le_pow_right p.L_pos h

/-- `2 ^ (L ^ 498) ≤ r`. -/
theorem two_pow_le_r (p : Params) : 2 ^ (p.L ^ 498) ≤ p.r := by
  by_cases h : 2 ^ (p.L ^ 498) ≤ p.r
  · exact h
  · exfalso
    have hlt : p.r + 1 ≤ 2 ^ (p.L ^ 498) := by omega
    have hpow := nat_pow_le_pow_left hlt 300
    rw [← Nat.pow_mul] at hpow
    have hexp : p.L ^ 498 * 300 ≤ p.L ^ 499 := by
      rw [Nat.pow_succ p.L 498]
      exact Nat.mul_le_mul_left (p.L ^ 498) (show 300 ≤ p.L by have := p.hL; omega)
    have h2 := nat_pow_le_pow_right (a := 2) (by decide) hexp
    have := p.hv_lb
    have := p.hr_hi
    omega

/-- `L ^ m ≤ 2 ^ (m * L)` for every `m`. -/
theorem L_pow_le_two_pow (p : Params) (m : Nat) : p.L ^ m ≤ 2 ^ (m * p.L) := by
  have h := nat_pow_le_pow_left (nat_le_two_pow p.L) m
  rw [← Nat.pow_mul, Nat.mul_comm] at h
  exact h

/-- For `m ≤ L ^ 497`, `L ^ m ≤ r`! In particular `L ^ 2000 ≤ r` and `(L^2206)^(L^481) ≤ r`. -/
theorem L_pow_le_r (p : Params) {m : Nat} (hm : m ≤ p.L ^ 497) : p.L ^ m ≤ p.r := by
  have h1 := p.L_pow_le_two_pow m
  have h2 : m * p.L ≤ p.L ^ 498 := by
    rw [Nat.pow_succ p.L 497]
    exact Nat.mul_le_mul_right p.L hm
  have h3 := nat_pow_le_pow_right (a := 2) (by decide) h2
  exact Nat.le_trans h1 (Nat.le_trans h3 p.two_pow_le_r)

theorem L2000_le_r (p : Params) : p.L ^ 2000 ≤ p.r := by
  apply p.L_pow_le_r
  have h1 : 2000 ≤ p.L ^ 2 := by
    have hL := p.hL
    have : 1000 * 1000 ≤ p.L * p.L := Nat.mul_le_mul hL hL
    have hp : p.L ^ 2 = p.L * p.L := by simp [Nat.pow_succ]
    omega
  exact Nat.le_trans h1 (p.L_pow_mono (by decide))

theorem r_ge_600 (p : Params) : 600 ≤ p.r := by
  have h1 := p.L2000_le_r
  have h2 : p.L ≤ p.L ^ 2000 := by
    have := p.L_pow_mono (m := 1) (n := 2000) (by decide)
    simpa using this
  have := p.hL
  omega

/-- Key Section 2 class-count bound: `(L ^ 2206) ^ (L ^ 481) ≤ r` (zero logarithms!). -/
theorem class_budget_le_r (p : Params) : (p.L ^ 2206) ^ (p.L ^ 481) ≤ p.r := by
  rw [← Nat.pow_mul]
  apply p.L_pow_le_r
  have h2206 : 2206 ≤ p.L ^ 2 := by
    have hL := p.hL
    have : 1000 * 1000 ≤ p.L * p.L := Nat.mul_le_mul hL hL
    have hp : p.L ^ 2 = p.L * p.L := by simp [Nat.pow_succ]
    omega
  have hmul : 2206 * p.L ^ 481 ≤ p.L ^ 2 * p.L ^ 481 := Nat.mul_le_mul_right _ h2206
  rw [← Nat.pow_add] at hmul
  exact Nat.le_trans hmul (p.L_pow_mono (by decide))

/-- `q^3 ≤ v < 2 * q^3`. -/
theorem q3_le_v (p : Params) : p.q ^ 3 ≤ p.v := by
  unfold q
  rw [← Nat.pow_mul]
  exact p.hr_lo

theorem v_lt_two_q3 (p : Params) : p.v < 2 * p.q ^ 3 := by
  unfold q
  rw [← Nat.pow_mul]
  exact Nat.lt_of_lt_of_le p.hr_hi (succ_pow300_le_two p.r p.r_ge_600)

/-- `L ^ 200000 ≤ q` (hence `L ^ 100000 ≤ q`). -/
theorem L200000_le_q (p : Params) : p.L ^ 200000 ≤ p.q := by
  unfold q
  have h := nat_pow_le_pow_left p.L2000_le_r 100
  rw [← Nat.pow_mul] at h
  exact h

theorem L100000_le_q (p : Params) : p.L ^ 100000 ≤ p.q :=
  Nat.le_trans (p.L_pow_mono (by decide)) p.L200000_le_q

theorem q_pos (p : Params) : 0 < p.q :=
  Nat.lt_of_lt_of_le (Nat.pow_pos p.L_pos) p.L100000_le_q

theorem v_pos (p : Params) : 0 < p.v :=
  Nat.lt_of_lt_of_le (Nat.pow_pos p.q_pos) p.q3_le_v

theorem N_pos (p : Params) : 0 < p.N :=
  Nat.lt_of_lt_of_le (Nat.mul_pos p.v_pos p.v_pos) p.hv_le_N

/-- Contradiction bound in pure Nat: `E ≤ 2 * L * q^2` (since `E^3 ≤ L^3 v^2 < 4 L^3 q^6 < (2 L q^2)^3`). -/
theorem E_le_two_L_q2 (p : Params) : p.E ≤ 2 * p.L * p.q ^ 2 := by
  by_cases h : p.E ≤ 2 * p.L * p.q ^ 2
  · exact h
  · exfalso
    have hgt : 2 * p.L * p.q ^ 2 < p.E := by omega
    have hcube : (2 * p.L * p.q ^ 2) ^ 3 < p.E ^ 3 := nat_pow_lt_pow_left hgt 3 (by decide)
    -- Compute (2 * L * q^2)^3 = 8 * L^3 * q^6
    have hlhs : (2 * p.L * p.q ^ 2) ^ 3 = 8 * p.L ^ 3 * (p.q ^ 3) ^ 2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    -- Upper bound L^3 * v^2 < 4 * L^3 * (q^3)^2
    have hv2 : p.v ^ 2 < 4 * (p.q ^ 3) ^ 2 := by
      have hv := p.v_lt_two_q3
      have hsq : p.v ^ 2 < (2 * p.q ^ 3) ^ 2 := nat_pow_lt_pow_left hv 2 (by decide)
      have heq : (2 * p.q ^ 3) ^ 2 = 4 * (p.q ^ 3) ^ 2 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      omega
    have hL3pos : 0 < p.L ^ 3 := Nat.pow_pos p.L_pos
    have hrub : p.L ^ 3 * p.v ^ 2 < 4 * p.L ^ 3 * (p.q ^ 3) ^ 2 := by
      have hm := Nat.mul_lt_mul_of_pos_left hv2 hL3pos
      have heq : p.L ^ 3 * (4 * (p.q ^ 3) ^ 2) = 4 * p.L ^ 3 * (p.q ^ 3) ^ 2 := by ac_rfl
      omega
    -- Transfer p.hE_ub from Int to Nat
    have hE_nat : p.E ^ 3 ≤ p.L ^ 3 * p.v ^ 2 := by
      have hint := p.hE_ub
      change ((p.E : Int) ^ 3) ≤ (p.L : Int) ^ 3 * ((p.v : Int) ^ 2) at hint
      have h1 : ((p.E ^ 3 : Nat) : Int) = (p.E : Int) ^ 3 := by
        simp [Nat.pow_succ, Int.pow_succ, int_pow_zero]
      have h2 : ((p.L ^ 3 * p.v ^ 2 : Nat) : Int) = (p.L : Int) ^ 3 * ((p.v : Int) ^ 2) := by
        simp [Nat.pow_succ, Int.pow_succ, int_pow_zero]
      omega
    have h48 : 4 * p.L ^ 3 * (p.q ^ 3) ^ 2 ≤ 8 * p.L ^ 3 * (p.q ^ 3) ^ 2 := by
      have e1 : 4 * p.L ^ 3 * (p.q ^ 3) ^ 2 = 4 * (p.L ^ 3 * (p.q ^ 3) ^ 2) := by ac_rfl
      have e2 : 8 * p.L ^ 3 * (p.q ^ 3) ^ 2 = 8 * (p.L ^ 3 * (p.q ^ 3) ^ 2) := by ac_rfl
      omega
    omega

/-- `E ≤ v` (in fact `L^99998 * E ≤ v`). -/
theorem E_le_v (p : Params) : p.E ≤ p.v := by
  have h1 := p.E_le_two_L_q2
  have h2 : 2 * p.L ≤ p.q := by
    have hL := p.hL
    have hL2 : 2 * p.L ≤ p.L ^ 2 := by
      have : p.L ^ 2 = p.L * p.L := by simp [Nat.pow_succ]
      have : 2 * p.L ≤ 1000 * p.L := Nat.mul_le_mul_right p.L (by decide)
      have : 1000 * p.L ≤ p.L * p.L := Nat.mul_le_mul_right p.L hL
      omega
    exact Nat.le_trans hL2 (Nat.le_trans (p.L_pow_mono (by decide)) p.L100000_le_q)
  have h3 : 2 * p.L * p.q ^ 2 ≤ p.q * p.q ^ 2 := Nat.mul_le_mul_right _ h2
  have h4 : p.q * p.q ^ 2 = p.q ^ 3 := by simp [Nat.pow_succ]; ac_rfl
  have h5 := p.q3_le_v
  omega

theorem k_le_two_v (p : Params) : p.k ≤ 2 * p.v := by
  unfold k
  have hq := p.L100000_le_q
  have hL := p.hL
  have hv : 2 ≤ p.v := by
    have h1 : p.L ≤ p.q := Nat.le_trans (by simpa using p.L_pow_mono (m := 1) (n := 100000) (by decide)) hq
    have h2 : p.q ≤ p.q ^ 3 := by
      have hqp := p.q_pos
      have : p.q ^ 3 = p.q * (p.q * p.q) := by simp [Nat.pow_succ]; ac_rfl
      have hqq : 1 ≤ p.q * p.q := Nat.mul_le_mul hqp hqp
      have := Nat.mul_le_mul_left p.q hqq
      omega
    have := p.q3_le_v
    omega
  omega

theorem v_add_E_le_two_v (p : Params) : p.v + p.E ≤ 2 * p.v := by
  have := p.E_le_v; omega

theorem N_le_two_v2 (p : Params) : p.N ≤ 2 * (p.v * p.v) := by
  have hE : p.N = p.v * p.v + p.E := (Nat.add_sub_of_le p.hv_le_N).symm
  have h1 := p.E_le_v
  have h2 : p.v ≤ p.v * p.v := Nat.le_mul_of_pos_left p.v p.v_pos
  omega

/-- Convenience power identities for `r`, `q = r^100`, `Dstar = r^275`. -/
theorem Dstar_mul_r25 (p : Params) : p.Dstar * p.r ^ 25 = p.q ^ 3 := by
  unfold Dstar q
  rw [← Nat.pow_add, ← Nat.pow_mul]

theorem Dstar_sq_mul_r50 (p : Params) : p.Dstar ^ 2 * p.r ^ 50 = (p.q ^ 3) ^ 2 := by
  unfold Dstar q
  rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_mul, ← Nat.pow_mul]

theorem q2_mul_r75 (p : Params) : p.q ^ 2 * p.r ^ 75 = p.Dstar := by
  unfold Dstar q
  rw [← Nat.pow_mul, ← Nat.pow_add]

theorem Dstar_mul_r_mul_r24 (p : Params) : p.Dstar * p.r * p.r ^ 24 = p.q ^ 3 := by
  unfold Dstar q
  rw [Nat.mul_assoc, show p.r * p.r ^ 24 = p.r ^ 25 by rw [Nat.mul_comm, ← Nat.pow_succ],
      ← Nat.pow_add, ← Nat.pow_mul]

end Params

end DivLean
