import DivParams

/-!
Core Lean 4.9.0 end-to-end formalization of Proof.md — Module 2: DivRows.
Section 0 (from coverage to signed agreements) and Section 1 (typical rows G_0, G,
row-sum/square-sum bounds, exact integer operator norm on X_{G_0}, Y_{r,I_0} bounds,
Markov retention `10 * |G| ≥ 9 * N`, and light/non-light bounds on G).
Zero real numbers, zero rationals, zero Mathlib.
-/
namespace DivLean
open DivCounting DivAveraging DivClasses
set_option maxHeartbeats 2500000

/-! ## General Helper Lemmas for Finite Sums & Cauchy -/

theorem vec_cauchy {m : Nat} (a b : Fin m → Int) :
    sq (sumInt m (fun i => a i * b i)) ≤ norm2 a * norm2 b := by
  have h := pair_cauchy (t := 1) (b := m) (fun _ i => a i) (fun _ i => b i)
  simpa [pair, rowEnergy, norm2, sumInt] using h

theorem two_mul_abs_le_sq_add (x y : Int) :
    2 * (x * y) ≤ x * x + y * y ∧ -(2 * (x * y)) ≤ x * x + y * y := by
  have h1 := int_sq_nonneg (x - y)
  have h2 := int_sq_nonneg (x + y)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at h1
  rw [Int.add_mul, Int.mul_add, Int.mul_add] at h2
  have hc : y * x = x * y := Int.mul_comm _ _
  omega

theorem int_abs_le_sq (x : Int) : x ≤ x * x ∧ -x ≤ x * x := by
  by_cases hx : 0 ≤ x
  · by_cases h0 : x = 0
    · subst h0; decide
    · have h1 : 1 ≤ x := by omega
      have h2 := Int.mul_le_mul_of_nonneg_right h1 hx
      omega
  · have h1 : 1 ≤ -x := by omega
    have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ -x)
    have h3 : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

theorem int_abs_mul_le (c x y : Int) (hc : 0 ≤ c) :
    2 * (c * (x * y)) ≤ c * (x * x + y * y) ∧
    2 * ((-c) * (x * y)) ≤ c * (x * x + y * y) := by
  have ⟨h1, h2⟩ := two_mul_abs_le_sq_add x y
  have m1 := Int.mul_le_mul_of_nonneg_left h1 hc
  have m2 := Int.mul_le_mul_of_nonneg_left h2 hc
  have e1 : c * (2 * (x * y)) = 2 * (c * (x * y)) := by ac_rfl
  have e2 : c * (-(2 * (x * y))) = 2 * ((-c) * (x * y)) := by
    rw [Int.mul_neg, Int.neg_mul, Int.mul_neg]; ac_rfl
  omega

/-- Pure-integer duality for operator norm: `||M^t z||^2 ≤ C ||z||^2` implies `||M d||^2 ≤ C ||d||^2`. -/
theorem op_norm_transpose {m n : Nat} (M : Rect m n) (C : Int) (hC : 0 ≤ C)
    (ht : ∀ z : Fin m → Int, norm2 (fun j => sumInt m (fun i => M i j * z i)) ≤ C * norm2 z)
    (d : Fin n → Int) :
    norm2 (product M d) ≤ C * norm2 d := by
  let z := product M d
  let w : Fin n → Int := fun j => sumInt m (fun i => M i j * z i)
  have hip : norm2 z = sumInt n (fun j => w j * d j) := by
    unfold norm2 sq
    have h1 : ∀ i, z i * z i = sumInt n (fun j => M i j * z i * d j) := by
      intro i
      conv => lhs; rhs; change sumInt n (fun j => M i j * d j)
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro j; ac_rfl
    rw [sumInt_congr h1, sumInt_swap]
    apply sumInt_congr; intro j
    rw [sumInt_mul_right]
  have hc := vec_cauchy w d
  rw [← hip] at hc
  have hwt : norm2 w ≤ C * norm2 z := ht z
  have hmul := Int.mul_le_mul_of_nonneg_right hwt (norm_pos d)
  have hchain : norm2 z * norm2 z ≤ norm2 z * (C * norm2 d) := by
    unfold sq at hc
    have eR : C * norm2 z * norm2 d = norm2 z * (C * norm2 d) := by ac_rfl
    omega
  by_cases hz : norm2 z = 0
  · rw [hz]; exact Int.mul_nonneg hC (norm_pos d)
  · have hzpos : 0 < norm2 z := by have := norm_pos z; omega
    exact Int.le_of_mul_le_mul_left hchain hzpos

/-- Integer Markov inequality: if `f i ≥ 0` and `B > 0`, then `B * #{i : f i > T} ≤ ∑ f i`
    whenever `B ≤ T` (in fact `T * #{i : f i > T} ≤ ∑ f i`). -/
theorem markov_int {m : Nat} (f : Fin m → Int) (hf : ∀ i, 0 ≤ f i) (T : Int) :
    T * sumInt m (fun i => if T < f i then 1 else 0) ≤ sumInt m f := by
  rw [← sumInt_mul_left]
  apply sumInt_mono; intro i
  by_cases h : T < f i
  · rw [if_pos h, Int.mul_one]; omega
  · rw [if_neg h, Int.mul_zero]; exact hf i

theorem count_union_le {m : Nat} (p q : Fin m → Prop) [DecidablePred p] [DecidablePred q] :
    sumInt m (fun i => if p i ∨ q i then (1 : Int) else 0) ≤
      sumInt m (fun i => if p i then 1 else 0) + sumInt m (fun i => if q i then 1 else 0) := by
  rw [← sumInt_add]
  apply sumInt_mono; intro i
  by_cases hp : p i <;> by_cases hq : q i <;> simp [hp, hq]

/-! ## Section 0: Consequences of Strength-Two Coverage -/

def IsCoveringArray {N v : Nat} (A : Fin N → Fin (v + 2) → Fin v) : Prop :=
  ∀ (c1 c2 : Fin (v + 2)), c1 ≠ c2 → ∀ (a1 a2 : Fin v),
    ∃ r : Fin N, A r c1 = a1 ∧ A r c2 = a2

section CoverageBasics
variable {N v : Nat} (A : Fin N → Fin (v + 2) → Fin v) (hcov : IsCoveringArray A)

theorem cell_ge_one (c1 c2 : Fin (v + 2)) (hne : c1 ≠ c2) (a1 a2 : Fin v) :
    1 ≤ cell A c1 a1 c2 a2 := by
  rcases hcov c1 c2 hne a1 a2 with ⟨r0, hr1, hr2⟩
  unfold cell
  have hle : sumInt N (fun r => if r = r0 then (1 : Int) else 0) ≤
      sumInt N (fun r => B_arr A r c1 a1 * B_arr A r c2 a2) := by
    apply sumInt_mono; intro r
    unfold B_arr ind
    by_cases hr : r = r0
    · subst hr; simp [hr1, hr2]
    · rw [if_neg hr]
      by_cases h1 : A r c1 = a1 <;> by_cases h2 : A r c2 = a2 <;> simp [h1, h2]
  rw [sumInt_delta r0 (fun _ => 1)] at hle
  exact hle

theorem sum_cell_col (c1 c2 : Fin (v + 2)) (a1 : Fin v) :
    sumInt v (fun a2 => cell A c1 a1 c2 a2) = freq A c1 a1 := by
  unfold cell freq
  rw [sumInt_swap]
  apply sumInt_congr; intro r
  rw [sumInt_mul_left, sum_B_sym, Int.mul_one]

theorem sum_d_col (c1 c2 : Fin (v + 2)) (a1 : Fin v) :
    sumInt v (fun a2 => cell A c1 a1 c2 a2 - 1) = exc A c1 a1 := by
  rw [sumInt_sub, sum_cell_col, sumInt_const, Int.mul_one]
  rfl

theorem exc_nonneg (c1 : Fin (v + 2)) (a1 : Fin v) : 0 ≤ exc A c1 a1 := by
  have hex : ∃ c2 : Fin (v + 2), c1 ≠ c2 := by
    by_cases h0 : c1.val = 0
    · refine ⟨⟨1, by omega⟩, fun heq => ?_⟩
      have := congrArg Fin.val heq; simp at this; omega
    · refine ⟨⟨0, by omega⟩, fun heq => ?_⟩
      have := congrArg Fin.val heq; simp at this; omega
  rcases hex with ⟨c2, hne⟩
  rw [← sum_d_col A c1 c2 a1]
  apply sumInt_nonneg; intro a2
  have := cell_ge_one A hcov c1 c2 hne a1 a2
  omega

theorem sum_exc_col (c : Fin (v + 2)) :
    sumInt v (fun a => exc A c a) = (N : Int) - (v : Int) * (v : Int) := by
  unfold exc freq
  rw [sumInt_sub, sumInt_swap, sumInt_const]
  have h1 : sumInt N (fun r => sumInt v (fun a => B_arr A r c a)) = (N : Int) := by
    rw [sumInt_congr (fun r => sum_B_sym A r c), sumInt_const, Int.mul_one]
  rw [h1]

theorem v2_le_N : v * v ≤ N := by
  have h0 : 0 ≤ sumInt v (fun a => exc A ⟨0, by omega⟩ a) :=
    sumInt_nonneg (fun a => exc_nonneg A hcov ⟨0, by omega⟩ a)
  rw [sum_exc_col] at h0
  have _hcast : ((v * v : Nat) : Int) = (v : Int) * (v : Int) := by simp
  have _hle : ((v * v : Nat) : Int) ≤ (N : Int) := by omega
  omega

theorem cell_sym (c1 c2 : Fin (v + 2)) (a1 a2 : Fin v) :
    cell A c1 a1 c2 a2 = cell A c2 a2 c1 a1 := by
  unfold cell; apply sumInt_congr; intro r; exact Int.mul_comm _ _

theorem d_le_exc_left (c1 c2 : Fin (v + 2)) (hne : c1 ≠ c2) (a1 a2 : Fin v) :
    cell A c1 a1 c2 a2 - 1 ≤ exc A c1 a1 := by
  rw [← sum_d_col A c1 c2 a1]
  have hle : sumInt v (fun a => if a = a2 then cell A c1 a1 c2 a - 1 else 0) ≤
      sumInt v (fun a => cell A c1 a1 c2 a - 1) := by
    apply sumInt_mono; intro a
    by_cases ha : a = a2
    · rw [if_pos ha]; exact Int.le_refl _
    · rw [if_neg ha]; have := cell_ge_one A hcov c1 c2 hne a1 a; omega
  rw [sumInt_delta a2 (fun a => cell A c1 a1 c2 a - 1)] at hle
  exact hle

theorem d_le_exc_right (c1 c2 : Fin (v + 2)) (hne : c1 ≠ c2) (a1 a2 : Fin v) :
    cell A c1 a1 c2 a2 - 1 ≤ exc A c2 a2 := by
  rw [cell_sym]
  exact d_le_exc_left A hcov c2 c1 hne.symm a2 a1

theorem D_nonneg (c1 c2 : Fin (v + 2)) (a1 a2 : Fin v) :
    0 ≤ D_arr A c1 a1 c2 a2 := by
  unfold D_arr
  by_cases hc : c1 = c2
  · rw [if_pos hc]
    by_cases ha : a1 = a2
    · rw [if_pos ha]; exact exc_nonneg A hcov c1 a1
    · rw [if_neg ha]; exact Int.le_refl 0
  · rw [if_neg hc]; have := cell_ge_one A hcov c1 c2 hc a1 a2; omega

theorem D_le_exc_left (c1 c2 : Fin (v + 2)) (a1 a2 : Fin v) :
    D_arr A c1 a1 c2 a2 ≤ exc A c1 a1 := by
  unfold D_arr
  by_cases hc : c1 = c2
  · rw [if_pos hc]
    by_cases ha : a1 = a2
    · rw [if_pos ha]; exact Int.le_refl _
    · rw [if_neg ha]; exact exc_nonneg A hcov c1 a1
  · rw [if_neg hc]; exact d_le_exc_left A hcov c1 c2 hc a1 a2

theorem D_le_exc_right (c1 c2 : Fin (v + 2)) (a1 a2 : Fin v) :
    D_arr A c1 a1 c2 a2 ≤ exc A c2 a2 := by
  unfold D_arr
  by_cases hc : c1 = c2
  · rw [if_pos hc]
    by_cases ha : a1 = a2
    · subst hc; subst ha; rw [if_pos rfl]; exact Int.le_refl _
    · rw [if_neg ha]; exact exc_nonneg A hcov c2 a2
  · rw [if_neg hc]; exact d_le_exc_right A hcov c1 c2 hc a1 a2

theorem sum_col_D (c2 : Fin (v + 2)) (a2 : Fin v) :
    sumInt (v + 2) (fun c1 => sumInt v (fun a1 => D_arr A c1 a1 c2 a2)) =
      ((v + 2 : Nat) : Int) * exc A c2 a2 := by
  have hcol : ∀ c1 : Fin (v + 2),
      sumInt v (fun a1 => D_arr A c1 a1 c2 a2) = exc A c2 a2 := by
    intro c1
    unfold D_arr
    by_cases hc : c1 = c2
    · subst hc
      simp only [↓reduceIte]
      exact sumInt_delta a2 (fun a1 => exc A c1 a1)
    · simp only [hc, ↓reduceIte]
      have hsym : ∀ a1, cell A c1 a1 c2 a2 - 1 = cell A c2 a2 c1 a1 - 1 := fun a1 => by
        rw [cell_sym]
      rw [sumInt_congr hsym]
      exact sum_d_col A c2 c1 a2
  rw [sumInt_congr hcol, sumInt_const]

theorem Y_nonneg (r : Fin N) (c2 : Fin (v + 2)) (a2 : Fin v) :
    0 ≤ Y_arr A r c2 a2 := by
  unfold Y_arr
  apply sumInt_nonneg; intro c1
  rw [sum_B_val]
  exact D_nonneg A hcov c1 c2 (A r c1) a2

theorem Y_le_h (r : Fin N) (c2 : Fin (v + 2)) (a2 : Fin v) :
    Y_arr A r c2 a2 ≤ h_arr A r := by
  unfold Y_arr h_arr
  apply sumInt_mono; intro c1
  rw [sum_B_val]
  exact D_le_exc_left A hcov c1 c2 (A r c1) a2

theorem h_nonneg (r : Fin N) : 0 ≤ h_arr A r := by
  unfold h_arr
  exact sumInt_nonneg (fun c => exc_nonneg A hcov c (A r c))

theorem sum_h_le :
    let E : Int := (N : Int) - (v : Int) * (v : Int)
    sumInt N (fun r => h_arr A r) ≤ ((v + 2 : Nat) : Int) * ((v : Int) + E) * E := by
  intro E
  unfold h_arr
  rw [sumInt_swap]
  have hcol : ∀ c : Fin (v + 2),
      sumInt N (fun r => exc A c (A r c)) ≤ ((v : Int) + E) * E := by
    intro c
    have hexp : sumInt N (fun r => exc A c (A r c)) =
        sumInt v (fun a => freq A c a * exc A c a) := by
      have h1 : ∀ r, exc A c (A r c) = sumInt v (fun a => B_arr A r c a * exc A c a) :=
        fun r => (sum_B_val A r c (fun a => exc A c a)).symm
      rw [sumInt_congr h1, sumInt_swap]
      apply sumInt_congr; intro a
      rw [sumInt_mul_right]; rfl
    rw [hexp]
    have hle : sumInt v (fun a => freq A c a * exc A c a) ≤
        sumInt v (fun a => ((v : Int) + E) * exc A c a) := by
      apply sumInt_mono; intro a
      have hex_nn := exc_nonneg A hcov c a
      have hex_le : exc A c a ≤ E := by
        change exc A c a ≤ (N : Int) - (v : Int) * (v : Int)
        rw [← sum_exc_col A c]
        have hm : sumInt v (fun a' => if a' = a then exc A c a' else 0) ≤
            sumInt v (fun a' => exc A c a') := by
          apply sumInt_mono; intro a'
          by_cases ha : a' = a
          · rw [if_pos ha]; exact Int.le_refl _
          · rw [if_neg ha]; exact exc_nonneg A hcov c a'
        rw [sumInt_delta a (fun a' => exc A c a')] at hm
        exact hm
      have hfreq : freq A c a = (v : Int) + exc A c a := by unfold exc; omega
      rw [hfreq]
      exact Int.mul_le_mul_of_nonneg_right (by omega) hex_nn
    rw [sumInt_mul_left, sum_exc_col] at hle
    exact hle
  have htot := sumInt_mono hcol
  rw [sumInt_const] at htot
  have hassoc : ((v + 2 : Nat) : Int) * (((v : Int) + E) * E) =
      ((v + 2 : Nat) : Int) * ((v : Int) + E) * E := by ac_rfl
  omega

/-! ## Row Quantities R_r, Scaled Weight b_scaled, and Eq. (1) -/

def R_arr (r : Fin N) : Int :=
  sumInt (v + 2) (fun c1 => sumInt (v + 2) (fun c2 =>
    if c1 = c2 then 0 else cell A c1 (A r c1) c2 (A r c2) - 1))

/-- Exact common integer denominator for all cell sizes `1 + d_{xy}` across distinct columns. -/
def cellDenom : Int :=
  prodInt (v + 2) (fun c1 => prodInt v (fun a1 =>
    prodInt (v + 2) (fun c2 => prodInt v (fun a2 =>
      if c1 = c2 then 1 else cell A c1 a1 c2 a2))))

theorem cellDenom_pos : 0 < cellDenom A := by
  unfold cellDenom
  apply prodInt_pos; intro c1
  apply prodInt_pos; intro a1
  apply prodInt_pos; intro c2
  apply prodInt_pos; intro a2
  by_cases hc : c1 = c2
  · rw [if_pos hc]; omega
  · rw [if_neg hc]; have := cell_ge_one A hcov c1 c2 hc a1 a2; omega

theorem cell_dvd_cellDenom (c1 c2 : Fin (v + 2)) (hne : c1 ≠ c2) (a1 a2 : Fin v) :
    cell A c1 a1 c2 a2 ∣ cellDenom A := by
  unfold cellDenom
  have d1 := dvd_prodInt (fun c => prodInt v (fun a =>
    prodInt (v + 2) (fun c' => prodInt v (fun a' =>
      if c = c' then 1 else cell A c a c' a')))) c1
  have d2 := dvd_prodInt (fun a => prodInt (v + 2) (fun c' => prodInt v (fun a' =>
    if c1 = c' then 1 else cell A c1 a c' a'))) a1
  have d3 := dvd_prodInt (fun c' => prodInt v (fun a' =>
    if c1 = c' then 1 else cell A c1 a1 c' a')) c2
  have d4 := dvd_prodInt (fun a' => if c1 = c2 then 1 else cell A c1 a1 c2 a') a2
  rw [if_neg hne] at d4
  exact Int.dvd_trans d4 (Int.dvd_trans d3 (Int.dvd_trans d2 d1))

def b_scaled (r : Fin N) : Int :=
  sumInt (v + 2) (fun c1 => sumInt (v + 2) (fun c2 =>
    if c1 = c2 then 0 else
      (cellDenom A / cell A c1 (A r c1) c2 (A r c2)) *
        (cell A c1 (A r c1) c2 (A r c2) - 1)))

theorem b_scaled_nonneg (r : Fin N) : 0 ≤ b_scaled A r := by
  unfold b_scaled
  apply sumInt_nonneg; intro c1
  apply sumInt_nonneg; intro c2
  by_cases hc : c1 = c2
  · rw [if_pos hc]; exact Int.le_refl 0
  · rw [if_neg hc]
    have hc1 := cell_ge_one A hcov c1 c2 hc (A r c1) (A r c2)
    have hd := cellDenom_pos A hcov
    exact Int.mul_nonneg (Int.ediv_nonneg (by omega) (by omega)) (by omega)

theorem sum_b_scaled :
    sumInt N (fun r => b_scaled A r) =
      cellDenom A * (((v + 2 : Nat) : Int) * ((v + 1 : Nat) : Int) *
        ((N : Int) - (v : Int) * (v : Int))) := by
  unfold b_scaled
  rw [sumInt_swap]
  have h1 : ∀ c1 : Fin (v + 2),
      sumInt N (fun r => sumInt (v + 2) (fun c2 =>
        if c1 = c2 then 0 else
          (cellDenom A / cell A c1 (A r c1) c2 (A r c2)) *
            (cell A c1 (A r c1) c2 (A r c2) - 1))) =
      cellDenom A * (((v + 1 : Nat) : Int) * ((N : Int) - (v : Int) * (v : Int))) := by
    intro c1
    rw [sumInt_swap]
    have h2 : ∀ c2 : Fin (v + 2),
        sumInt N (fun r => if c1 = c2 then 0 else
          (cellDenom A / cell A c1 (A r c1) c2 (A r c2)) *
            (cell A c1 (A r c1) c2 (A r c2) - 1)) =
        if c1 = c2 then 0 else cellDenom A * ((N : Int) - (v : Int) * (v : Int)) := by
      intro c2
      by_cases hc : c1 = c2
      · simp [hc, sumInt_zero]
      · simp only [hc, ↓reduceIte]
        have hexp : ∀ r, (cellDenom A / cell A c1 (A r c1) c2 (A r c2)) *
              (cell A c1 (A r c1) c2 (A r c2) - 1) =
            sumInt v (fun a1 => sumInt v (fun a2 =>
              B_arr A r c1 a1 * B_arr A r c2 a2 *
                ((cellDenom A / cell A c1 a1 c2 a2) * (cell A c1 a1 c2 a2 - 1)))) := by
          intro r
          have hstep : ∀ a1, sumInt v (fun a2 =>
              B_arr A r c1 a1 * B_arr A r c2 a2 *
                ((cellDenom A / cell A c1 a1 c2 a2) * (cell A c1 a1 c2 a2 - 1))) =
              B_arr A r c1 a1 * ((cellDenom A / cell A c1 a1 c2 (A r c2)) *
                (cell A c1 a1 c2 (A r c2) - 1)) := by
            intro a1
            have hre : (fun a2 => B_arr A r c1 a1 * B_arr A r c2 a2 *
                ((cellDenom A / cell A c1 a1 c2 a2) * (cell A c1 a1 c2 a2 - 1))) =
                (fun a2 => B_arr A r c2 a2 * (B_arr A r c1 a1 *
                  ((cellDenom A / cell A c1 a1 c2 a2) * (cell A c1 a1 c2 a2 - 1)))) := by
              funext a2; ac_rfl
            rw [hre, sum_B_val]
          rw [sumInt_congr hstep, sum_B_val]
        rw [sumInt_congr hexp, sumInt_swap]
        have hswap2 : ∀ a1, sumInt N (fun r => sumInt v (fun a2 =>
            B_arr A r c1 a1 * B_arr A r c2 a2 *
              ((cellDenom A / cell A c1 a1 c2 a2) * (cell A c1 a1 c2 a2 - 1)))) =
            sumInt v (fun a2 => cellDenom A * (cell A c1 a1 c2 a2 - 1)) := by
          intro a1
          rw [sumInt_swap]
          apply sumInt_congr; intro a2
          rw [sumInt_mul_right]
          change cell A c1 a1 c2 a2 * ((cellDenom A / cell A c1 a1 c2 a2) *
            (cell A c1 a1 c2 a2 - 1)) = _
          rw [← Int.mul_assoc, Int.mul_ediv_cancel' (cell_dvd_cellDenom A c1 c2 hc a1 a2)]
        rw [sumInt_congr hswap2]
        have hinner : ∀ a1, sumInt v (fun a2 => cellDenom A * (cell A c1 a1 c2 a2 - 1)) =
            cellDenom A * exc A c1 a1 := by
          intro a1; rw [sumInt_mul_left, sum_d_col A c1 c2 a1]
        rw [sumInt_congr hinner, sumInt_mul_left, sum_exc_col]
    rw [sumInt_congr h2]
    have hcnt : sumInt (v + 2) (fun c2 => if c1 = c2 then (0 : Int) else
        cellDenom A * ((N : Int) - (v : Int) * (v : Int))) =
        ((v + 1 : Nat) : Int) * (cellDenom A * ((N : Int) - (v : Int) * (v : Int))) := by
      have hne : ∀ c2 : Fin (v + 2),
          (if c1 = c2 then (0 : Int) else cellDenom A * ((N : Int) - (v : Int) * (v : Int))) =
          cellDenom A * ((N : Int) - (v : Int) * (v : Int)) -
            (if c1 = c2 then cellDenom A * ((N : Int) - (v : Int) * (v : Int)) else 0) := by
        intro c2; by_cases h : c1 = c2 <;> simp [h]
      rw [sumInt_congr hne, sumInt_sub, sumInt_const, sumInt_delta_sym]
      have hk : ((v + 2 : Nat) : Int) = ((v + 1 : Nat) : Int) + 1 := by omega
      rw [hk, Int.add_mul, Int.one_mul]; omega
    rw [hcnt]; ac_rfl
  rw [sumInt_congr h1, sumInt_const]
  ac_rfl

/-- Pure-integer weighted Cauchy: `W * R_r^2 ≤ b_scaled r * (R_r + h_r^2)`. -/
theorem R_sq_le_b_scaled (r : Fin N) :
    cellDenom A * sq (R_arr A r) ≤
      b_scaled A r * (R_arr A r + sq (h_arr A r)) := by
  let W := cellDenom A
  have hWpos : 0 < W := cellDenom_pos A hcov
  let d : Fin (v + 2) → Fin (v + 2) → Int := fun c1 c2 =>
    if c1 = c2 then 0 else cell A c1 (A r c1) c2 (A r c2) - 1
  let w : Fin (v + 2) → Fin (v + 2) → Int := fun c1 c2 =>
    if c1 = c2 then 0 else (W / cell A c1 (A r c1) c2 (A r c2)) * d c1 c2
  let u : Fin (v + 2) → Fin (v + 2) → Int := fun c1 c2 =>
    d c1 c2 * (1 + d c1 c2)
  -- Pointwise: 2 * W * d(a) * d(b) ≤ w(a) * u(b) + w(b) * u(a)
  have hpt : ∀ c1 c2 c3 c4 : Fin (v + 2),
      2 * (W * (d c1 c2 * d c3 c4)) ≤ w c1 c2 * u c3 c4 + w c3 c4 * u c1 c2 := by
    intro c1 c2 c3 c4
    by_cases h12 : c1 = c2
    · simp [d, w, u, h12]
    · by_cases h34 : c3 = c4
      · simp [d, w, u, h34]
      · let s1 := cell A c1 (A r c1) c2 (A r c2)
        let s2 := cell A c3 (A r c3) c4 (A r c4)
        have hs1 : 0 < s1 := by have := cell_ge_one A hcov c1 c2 h12 (A r c1) (A r c2); omega
        have hs2 : 0 < s2 := by have := cell_ge_one A hcov c3 c4 h34 (A r c3) (A r c4); omega
        have hd1 : 0 ≤ d c1 c2 := by change 0 ≤ if c1 = c2 then 0 else s1 - 1; rw [if_neg h12]; omega
        have hd2 : 0 ≤ d c3 c4 := by change 0 ≤ if c3 = c4 then 0 else s2 - 1; rw [if_neg h34]; omega
        have h1d1 : 1 + d c1 c2 = s1 := by change 1 + (if c1 = c2 then 0 else s1 - 1) = s1; rw [if_neg h12]; omega
        have h1d2 : 1 + d c3 c4 = s2 := by change 1 + (if c3 = c4 then 0 else s2 - 1) = s2; rw [if_neg h34]; omega
        have hcancel1 : s1 * (W / s1) = W := Int.mul_ediv_cancel' (cell_dvd_cellDenom A c1 c2 h12 (A r c1) (A r c2))
        have hcancel2 : s2 * (W / s2) = W := Int.mul_ediv_cancel' (cell_dvd_cellDenom A c3 c4 h34 (A r c3) (A r c4))
        -- Multiply desired inequality by s1 * s2 > 0: reduces to W * d1 * d2 * (s1 - s2)^2 ≥ 0
        have hsq : 0 ≤ W * (d c1 c2 * d c3 c4) * ((s1 - s2) * (s1 - s2)) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.mul_nonneg hd1 hd2)) (int_sq_nonneg (s1 - s2))
        have hmul : (s1 * s2) * (2 * (W * (d c1 c2 * d c3 c4))) ≤
            (s1 * s2) * (w c1 c2 * u c3 c4 + w c3 c4 * u c1 c2) := by
          have hw1 : w c1 c2 = (W / s1) * d c1 c2 := by change (if c1 = c2 then 0 else _) = _; rw [if_neg h12]
          have hw2 : w c3 c4 = (W / s2) * d c3 c4 := by change (if c3 = c4 then 0 else _) = _; rw [if_neg h34]
          have hu1 : u c1 c2 = d c1 c2 * s1 := by change d c1 c2 * (1 + d c1 c2) = _; rw [h1d1]
          have hu2 : u c3 c4 = d c3 c4 * s2 := by change d c3 c4 * (1 + d c3 c4) = _; rw [h1d2]
          rw [hw1, hw2, hu1, hu2, Int.mul_add]
          have eA : s1 * s2 * ((W / s1) * d c1 c2 * (d c3 c4 * s2)) =
              W * (d c1 c2 * d c3 c4) * (s2 * s2) := by
            calc s1 * s2 * ((W / s1) * d c1 c2 * (d c3 c4 * s2))
                = (s1 * (W / s1)) * (d c1 c2 * d c3 c4) * (s2 * s2) := by ac_rfl
              _ = W * (d c1 c2 * d c3 c4) * (s2 * s2) := by rw [hcancel1]
          have eB : s1 * s2 * ((W / s2) * d c3 c4 * (d c1 c2 * s1)) =
              W * (d c1 c2 * d c3 c4) * (s1 * s1) := by
            calc s1 * s2 * ((W / s2) * d c3 c4 * (d c1 c2 * s1))
                = (s2 * (W / s2)) * (d c1 c2 * d c3 c4) * (s1 * s1) := by ac_rfl
              _ = W * (d c1 c2 * d c3 c4) * (s1 * s1) := by rw [hcancel2]
          have eC : s1 * s2 * (2 * (W * (d c1 c2 * d c3 c4))) =
              W * (d c1 c2 * d c3 c4) * (2 * (s1 * s2)) := by ac_rfl
          rw [eA, eB, eC]
          have hexp : (s1 - s2) * (s1 - s2) = s1 * s1 + s2 * s2 - 2 * (s1 * s2) := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm s2 s1]; omega
          rw [hexp, Int.mul_sub, Int.mul_add] at hsq
          omega
        exact Int.le_of_mul_le_mul_left hmul (Int.mul_pos hs1 hs2)
  have hsum := sumInt_mono (fun c1 => sumInt_mono (fun c2 =>
    sumInt_mono (fun c3 => sumInt_mono (fun c4 => hpt c1 c2 c3 c4))))
  simp only [sumInt_add, sumInt_mul_left, sumInt_mul_right] at hsum
  have hR_eq : sumInt (v + 2) (fun c1 => sumInt (v + 2) (fun c2 => d c1 c2)) = R_arr A r := rfl
  have hb_eq : sumInt (v + 2) (fun c1 => sumInt (v + 2) (fun c2 => w c1 c2)) = b_scaled A r := by
    unfold b_scaled
    apply sumInt_congr; intro c1
    apply sumInt_congr; intro c2
    by_cases h : c1 = c2 <;> simp [w, d, W, h]
  have hu_le : sumInt (v + 2) (fun c1 => sumInt (v + 2) (fun c2 => u c1 c2)) ≤
      R_arr A r + sq (h_arr A r) := by
    have hsplit : ∀ c1 c2, u c1 c2 = d c1 c2 + d c1 c2 * d c1 c2 := by
      intro c1 c2; change d c1 c2 * (1 + d c1 c2) = _; rw [Int.mul_add, Int.mul_one]
    rw [sumInt_congr (fun c1 => sumInt_congr (fun c2 => hsplit c1 c2))]
    simp only [sumInt_add]
    have hsq_le : sumInt (v + 2) (fun c1 => sumInt (v + 2) (fun c2 => d c1 c2 * d c1 c2)) ≤
        sq (h_arr A r) := by
      unfold h_arr
      rw [expand_sq]
      apply sumInt_mono; intro c1
      apply sumInt_mono; intro c2
      by_cases hc : c1 = c2
      · subst hc
        simp only [d, ↓reduceIte, Int.mul_zero]
        exact Int.mul_nonneg (exc_nonneg A hcov c1 (A r c1)) (exc_nonneg A hcov c1 (A r c1))
      · simp only [d, hc, ↓reduceIte]
        have h1 := d_le_exc_left A hcov c1 c2 hc (A r c1) (A r c2)
        have h2 := d_le_exc_right A hcov c1 c2 hc (A r c1) (A r c2)
        have hnn : 0 ≤ cell A c1 (A r c1) c2 (A r c2) - 1 := by
          have := cell_ge_one A hcov c1 c2 hc (A r c1) (A r c2); omega
        exact Int.mul_le_mul h1 h2 hnn (exc_nonneg A hcov c1 (A r c1))
    change R_arr A r + _ ≤ _
    omega
  rw [hR_eq, hb_eq] at hsum
  have _hcomm : sumInt (v + 2) (fun c1 => sumInt (v + 2) (fun c2 => u c1 c2)) * b_scaled A r =
      b_scaled A r * sumInt (v + 2) (fun c1 => sumInt (v + 2) (fun c2 => u c1 c2)) := Int.mul_comm _ _
  have hbm := Int.mul_le_mul_of_nonneg_left hu_le (b_scaled_nonneg A hcov r)
  change cellDenom A * (R_arr A r * R_arr A r) ≤ b_scaled A r * (R_arr A r + sq (h_arr A r))
  change 2 * (cellDenom A * (R_arr A r * R_arr A r)) ≤ _ at hsum
  omega

/-- Eq. (1a): `∑_{s ≠ r} m_{rs} (m_{rs} - 1) = R_r`. -/
theorem eq1a_factorial_m (r : Fin N) :
    sumInt N (fun s => if s = r then 0 else m_arr A r s * (m_arr A r s - 1)) = R_arr A r := by
  have h1 : ∀ s, m_arr A r s * (m_arr A r s - 1) =
      sumInt (v + 2) (fun c1 => sumInt (v + 2) (fun c2 =>
        if c1 = c2 then 0 else ind (A r c1 = A s c1) * ind (A r c2 = A s c2))) := by
    intro s
    have hsq : m_arr A r s * m_arr A r s =
        sumInt (v + 2) (fun c1 => sumInt (v + 2) (fun c2 =>
          ind (A r c1 = A s c1) * ind (A r c2 = A s c2))) := expand_sq (fun c => ind (A r c = A s c))
    have hsplit : ∀ c1 c2, ind (A r c1 = A s c1) * ind (A r c2 = A s c2) =
        (if c1 = c2 then ind (A r c1 = A s c1) else 0) +
        (if c1 = c2 then 0 else ind (A r c1 = A s c1) * ind (A r c2 = A s c2)) := by
      intro c1 c2
      by_cases hc : c1 = c2
      · subst hc; simp only [↓reduceIte, Int.add_zero]; unfold ind; by_cases h : A r c1 = A s c1 <;> simp [h]
      · simp [hc]
    rw [sumInt_congr (fun c1 => sumInt_congr (fun c2 => hsplit c1 c2))] at hsq
    simp only [sumInt_add] at hsq
    have hdiag : sumInt (v + 2) (fun c1 => sumInt (v + 2) (fun c2 =>
        if c1 = c2 then ind (A r c1 = A s c1) else 0)) = m_arr A r s := by
      unfold m_arr
      apply sumInt_congr; intro c1
      exact sumInt_delta_sym c1 (fun _ => ind (A r c1 = A s c1))
    rw [hdiag] at hsq
    rw [Int.mul_sub, Int.mul_one]
    omega
  have hstep : ∀ s, (if s = r then (0 : Int) else m_arr A r s * (m_arr A r s - 1)) =
      sumInt (v + 2) (fun c1 => sumInt (v + 2) (fun c2 =>
        if c1 = c2 then 0 else (if s = r then 0 else ind (A r c1 = A s c1) * ind (A r c2 = A s c2)))) := by
    intro s
    by_cases hsr : s = r
    · simp [hsr, sumInt_zero]
    · simp only [hsr, ↓reduceIte, h1 s]
  rw [sumInt_congr hstep, sumInt_swap]
  unfold R_arr
  apply sumInt_congr; intro c1
  rw [sumInt_swap]
  apply sumInt_congr; intro c2
  by_cases hc : c1 = c2
  · simp [hc, sumInt_zero]
  · simp only [hc, ↓reduceIte]
    have hsplit : ∀ s, (if s = r then (0 : Int) else ind (A r c1 = A s c1) * ind (A r c2 = A s c2)) =
        B_arr A s c1 (A r c1) * B_arr A s c2 (A r c2) - (if s = r then 1 else 0) := by
      intro s
      unfold B_arr ind
      by_cases hsr : s = r
      · subst hsr; simp
      · rw [if_neg hsr, if_neg hsr, Int.sub_zero]
        by_cases h1 : A r c1 = A s c1 <;> by_cases h2 : A r c2 = A s c2
        · simp [h1, h2]
        · have h2' : A s c2 ≠ A r c2 := fun h => h2 h.symm
          simp [h1, h2, h2']
        · have h1' : A s c1 ≠ A r c1 := fun h => h1 h.symm
          simp [h1, h1', h2]
        · have h1' : A s c1 ≠ A r c1 := fun h => h1 h.symm
          have h2' : A s c2 ≠ A r c2 := fun h => h2 h.symm
          simp [h1, h1', h2, h2']
    rw [sumInt_congr hsplit, sumInt_sub, sumInt_delta r (fun _ => 1)]
    rfl

/-- Eq. (1c): `∑_s P_{rs}^2 = R_r - v + 2 + E - h_r`. -/
theorem eq1c_sum_sq_P (r : Fin N) :
    norm2 (P_arr A r) = R_arr A r - (v : Int) + 2 + ((N : Int) - (v : Int) * (v : Int)) - h_arr A r := by
  have hdiag : P_arr A r r = 1 := by
    unfold P_arr m_arr
    have hm : sumInt (v + 2) (fun c => ind (A r c = A r c)) = ((v + 2 : Nat) : Int) := by
      have : ∀ c, ind (A r c = A r c) = 1 := fun c => by unfold ind; simp
      rw [sumInt_congr this, sumInt_const, Int.mul_one]
    rw [hm]; omega
  have hexp : ∀ s, sq (P_arr A r s) =
      (if s = r then 1 else m_arr A r s * (m_arr A r s - 1)) -
      (if s = r then 0 else P_arr A r s) := by
    intro s
    by_cases hsr : s = r
    · subst hsr; simp [sq, hdiag]
    · simp only [hsr, ↓reduceIte]
      have hne : r ≠ s := fun h => hsr h.symm
      have hP : P_arr A r s = m_arr A r s - 1 := by unfold P_arr; simp [hne]
      rw [hP]; unfold sq
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      simp only [Int.one_mul, Int.mul_one]
  unfold norm2
  rw [sumInt_congr hexp, sumInt_sub]
  have hA : sumInt N (fun s => if s = r then (1 : Int) else m_arr A r s * (m_arr A r s - 1)) =
      1 + R_arr A r := by
    have hs : ∀ s, (if s = r then (1 : Int) else m_arr A r s * (m_arr A r s - 1)) =
        (if s = r then 1 else 0) + (if s = r then 0 else m_arr A r s * (m_arr A r s - 1)) := by
      intro s; by_cases h : s = r <;> simp [h]
    rw [sumInt_congr hs, sumInt_add, sumInt_delta r (fun _ => 1), eq1a_factorial_m]
  have hB : sumInt N (fun s => if s = r then 0 else P_arr A r s) =
      sumInt N (fun s => P_arr A r s) - 1 := by
    have hs : ∀ s, (if s = r then (0 : Int) else P_arr A r s) =
        P_arr A r s - (if s = r then P_arr A r s else 0) := by
      intro s; by_cases h : s = r <;> simp [h]
    rw [sumInt_congr hs, sumInt_sub, sumInt_delta r (fun s => P_arr A r s), hdiag]
  rw [hA, hB, row_sum_P]
  omega

theorem div_lt_of_lt_mul_right {i m v : Nat} (h : i < m * v) : i / v < m :=
  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h (Nat.mul_comm m v))

/-- Exact integer operator-norm bound on `X_v = v * B - J` restricted to any subset `S`
    where every `r ∈ S` satisfies `norm2 (P_arr A r) ≤ Pmax`. -/
theorem Xv_op_bound (S : Fin N → Int) (hS : ∀ r, S r = 0 ∨ S r = 1) (Pmax : Int)
    (hPmax : ∀ r, S r = 1 → norm2 (P_arr A r) ≤ Pmax) (hPnn : 0 ≤ Pmax)
    (d : Fin (v + 2) → Fin v → Int) :
    sumInt N (fun r => S r * sq (sumInt (v + 2) (fun c => sumInt v (fun a =>
      ((v : Int) * B_arr A r c a - 1) * d c a)))) ≤
    ((v : Int) * (v : Int) * ((v : Int) + Pmax)) *
      sumInt (v + 2) (fun c => sumInt v (fun a => sq (d c a))) := by
  let k := v + 2
  by_cases hv0 : v = 0
  · subst hv0
    have h0 : ∀ r, sumInt (0 + 2) (fun c => sumInt 0 (fun a => (((0 : Nat) : Int) * B_arr A r c a - 1) * d c a)) = 0 := by
      intro r; apply sumInt_eq_zero; intro c; rfl
    rw [sumInt_eq_zero (fun r => by rw [h0 r]; simp [sq])]
    exact Int.mul_nonneg (Int.mul_nonneg (int_sq_nonneg 0) (by omega))
      (sumInt_nonneg (fun _ => sumInt_nonneg (fun _ => sq_pos _)))
  · have hvpos : 0 < v := by omega
    let b := k * v
    let M : Rect N b := fun r idx =>
      S r * ((v : Int) * B_arr A r ⟨idx.val / v, div_lt_of_lt_mul_right idx.isLt⟩
        ⟨idx.val % v, Nat.mod_lt _ hvpos⟩ - 1)
    let dv : Fin b → Int := fun idx =>
      d ⟨idx.val / v, div_lt_of_lt_mul_right idx.isLt⟩
        ⟨idx.val % v, Nat.mod_lt _ hvpos⟩
    have hflat : ∀ (g : Fin k → Fin v → Int),
        sumInt (k * v) (fun idx =>
          g ⟨idx.val / v, div_lt_of_lt_mul_right idx.isLt⟩
            ⟨idx.val % v, Nat.mod_lt _ hvpos⟩) =
        sumInt k (fun c => sumInt v (fun a => g c a)) := by
      intro g
      have hgen : ∀ (m : Nat) (gm : Fin m → Fin v → Int),
          sumInt (m * v) (fun idx =>
            gm ⟨idx.val / v, div_lt_of_lt_mul_right idx.isLt⟩
              ⟨idx.val % v, Nat.mod_lt _ hvpos⟩) =
          sumInt m (fun c => sumInt v (fun a => gm c a)) := by
        intro m
        induction m with
        | zero =>
          intro gm
          have h0 : ∀ (a : Nat) (ha : a = 0 * v), sumInt a (fun idx : Fin a =>
              gm ⟨idx.val / v, div_lt_of_lt_mul_right (Nat.lt_of_lt_of_eq idx.isLt ha)⟩
                ⟨idx.val % v, Nat.mod_lt _ hvpos⟩) = 0 := by
            intro a ha
            have ha0 : a = 0 := by rw [ha, Nat.zero_mul]
            subst ha0; rfl
          exact h0 (0 * v) rfl
        | succ m ih =>
          intro gm
          have hmul : (m + 1) * v = m * v + v := Nat.succ_mul m v
          have hstep : ∀ (a : Nat) (ha : a = (m + 1) * v),
              sumInt a (fun idx : Fin a =>
                gm ⟨idx.val / v, div_lt_of_lt_mul_right (Nat.lt_of_lt_of_eq idx.isLt ha)⟩
                  ⟨idx.val % v, Nat.mod_lt _ hvpos⟩) =
              sumInt (m * v) (fun idx : Fin (m * v) =>
                gm ⟨idx.val / v, Nat.lt_of_lt_of_le (div_lt_of_lt_mul_right idx.isLt) (Nat.le_succ m)⟩
                  ⟨idx.val % v, Nat.mod_lt _ hvpos⟩) +
              sumInt v (fun a : Fin v => gm (Fin.last m) a) := by
            intro a ha
            have ha' : a = m * v + v := by rw [ha, hmul]
            subst ha'
            rw [sumInt_add_split]
            congr 1
            apply sumInt_congr; intro a
            have hdiv : (m * v + a.val) / v = m := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hvpos, Nat.div_eq_of_lt a.isLt, Nat.zero_add]
            have hmod : (m * v + a.val) % v = a.val := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
            have hf1 : (⟨(m * v + a.val) / v, div_lt_of_lt_mul_right (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left a.isLt (m * v)) ha)⟩ : Fin (m + 1)) = Fin.last m :=
              Fin.ext hdiv
            have hf2 : (⟨(m * v + a.val) % v, Nat.mod_lt _ hvpos⟩ : Fin v) = a := Fin.ext hmod
            rw [hf1, hf2]
          rw [hstep ((m + 1) * v) rfl]
          have hih := ih (fun c => gm c.castSucc)
          simp only [sumInt]
          rw [← hih]
          congr 1
      exact hgen k g
    -- Prove transpose bound: ||M^t z||^2 ≤ v^2 * (v + Pmax) * ||z||^2
    have hCnn : 0 ≤ (v : Int) * (v : Int) * ((v : Int) + Pmax) :=
      Int.mul_nonneg (int_sq_nonneg (v : Int)) (by omega)
    have hMt : ∀ z : Fin N → Int,
        norm2 (fun idx => sumInt N (fun r => M r idx * z r)) ≤
          ((v : Int) * (v : Int) * ((v : Int) + Pmax)) * norm2 z := by
      intro z
      let zs : Fin N → Int := fun r => S r * z r
      -- Expand norm2 (M^t z) = ∑_{r,s} zs r * zs s * (v^3 δ_{rs} + v^2 P_{rs} - 2 v)
      have hgram : norm2 (fun idx => sumInt N (fun r => M r idx * z r)) =
          sumInt N (fun r => sumInt N (fun s =>
            zs r * zs s * ((v : Int) * (v : Int) * (P_arr A r s + (if r = s then (v : Int) else 0)) - 2 * (v : Int)))) := by
        unfold norm2
        have h1 : ∀ idx : Fin b, sq (sumInt N (fun r => M r idx * z r)) =
            sumInt N (fun r => sumInt N (fun s => M r idx * z r * (M s idx * z s))) :=
          fun idx => expand_sq (fun r => M r idx * z r)
        rw [sumInt_congr h1, sumInt_swap]
        have h2 : ∀ r, sumInt b (fun idx => sumInt N (fun s => M r idx * z r * (M s idx * z s))) =
            sumInt N (fun s => zs r * zs s *
              sumInt k (fun c => sumInt v (fun a =>
                ((v : Int) * B_arr A r c a - 1) * ((v : Int) * B_arr A s c a - 1)))) := by
          intro r
          rw [sumInt_swap]
          apply sumInt_congr; intro s
          rw [← hflat (fun c a => ((v : Int) * B_arr A r c a - 1) * ((v : Int) * B_arr A s c a - 1))]
          rw [← sumInt_mul_left]
          apply sumInt_congr; intro idx
          change S r * _ * z r * (S s * _ * z s) = S r * z r * (S s * z s) * (_ * _)
          ac_rfl
        rw [sumInt_congr h2]
        apply sumInt_congr; intro r
        apply sumInt_congr; intro s
        congr 1
        -- Compute ∑_c ∑_a (v B_{rca} - 1)(v B_{sca} - 1) = v^2 m_{rs} - (v+2) v = v^2(P_{rs} + v δ_{rs}) - 2v
        have hexp_ca : ∀ c a, ((v : Int) * B_arr A r c a - 1) * ((v : Int) * B_arr A s c a - 1) =
            (v : Int) * (v : Int) * (B_arr A r c a * B_arr A s c a) -
            (v : Int) * B_arr A r c a - (v : Int) * B_arr A s c a + 1 := by
          intro c a
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
          simp only [Int.one_mul, Int.mul_one]
          have c1 : (v : Int) * B_arr A r c a * ((v : Int) * B_arr A s c a) =
              (v : Int) * (v : Int) * (B_arr A r c a * B_arr A s c a) := by ac_rfl
          omega
        rw [sumInt_congr (fun c => sumInt_congr (fun a => hexp_ca c a))]
        simp only [sumInt_add, sumInt_sub, sumInt_mul_left, sumInt_const, sum_B_sym, Int.mul_one]
        rw [← m_eq_BBt A r s]
        unfold P_arr
        have hk : ((v + 2 : Nat) : Int) = (v : Int) + 2 := by omega
        rw [hk]
        by_cases hrs : r = s
        · subst hrs
          simp only [↓reduceIte, Int.mul_sub, Int.mul_add, Int.add_mul, Int.mul_one]
          omega
        · simp only [hrs, ↓reduceIte, Int.add_zero, Int.sub_zero, Int.mul_sub, Int.add_mul, Int.mul_one]
          omega
      rw [hgram]
      -- Bound the -2v (∑ zs)^2 term ≤ 0, and bound ∑_{r,s} P_{rs} zs_r zs_s ≤ Pmax * ∑ zs_r^2
      have hterm_split : ∀ r s,
          zs r * zs s * ((v : Int) * (v : Int) * (P_arr A r s + (if r = s then (v : Int) else 0)) - 2 * (v : Int)) =
          (v : Int) * (v : Int) * (P_arr A r s * (zs r * zs s)) +
          (if r = s then (v : Int) * (v : Int) * (v : Int) * sq (zs r) else 0) -
          2 * (v : Int) * (zs r * zs s) := by
        intro r s
        rw [Int.mul_sub, Int.mul_add]
        by_cases hrs : r = s
        · subst hrs
          simp only [↓reduceIte, sq]
          rw [Int.mul_add]
          have e1 : zs r * zs r * ((v : Int) * (v : Int) * P_arr A r r) =
              (v : Int) * (v : Int) * (P_arr A r r * (zs r * zs r)) := by ac_rfl
          have e2 : zs r * zs r * ((v : Int) * (v : Int) * (v : Int)) =
              (v : Int) * (v : Int) * (v : Int) * (zs r * zs r) := by ac_rfl
          have e3 : zs r * zs r * (2 * (v : Int)) = 2 * (v : Int) * (zs r * zs r) := by ac_rfl
          omega
        · simp only [hrs, ↓reduceIte, Int.mul_zero, Int.add_zero]
          have e1 : zs r * zs s * ((v : Int) * (v : Int) * P_arr A r s) =
              (v : Int) * (v : Int) * (P_arr A r s * (zs r * zs s)) := by ac_rfl
          have e2 : zs r * zs s * (2 * (v : Int)) = 2 * (v : Int) * (zs r * zs s) := by ac_rfl
          omega
      rw [sumInt_congr (fun r => sumInt_congr (fun s => hterm_split r s))]
      simp only [sumInt_sub, sumInt_add, sumInt_mul_left]
      have hneg_J : 0 ≤ 2 * (v : Int) * sumInt N (fun i => zs i * sumInt N (fun j => zs j)) := by
        rw [sumInt_mul_right]
        exact Int.mul_nonneg (by omega) (int_sq_nonneg (sumInt N (fun j => zs j)))
      have hdiag_v : sumInt N (fun r => sumInt N (fun s =>
          if r = s then (v : Int) * (v : Int) * (v : Int) * sq (zs r) else 0)) =
          (v : Int) * (v : Int) * (v : Int) * norm2 zs := by
        have h1 : ∀ r, sumInt N (fun s =>
            if r = s then (v : Int) * (v : Int) * (v : Int) * sq (zs r) else 0) =
            (v : Int) * (v : Int) * (v : Int) * sq (zs r) :=
          fun r => sumInt_delta_sym r (fun _ => (v : Int) * (v : Int) * (v : Int) * sq (zs r))
        rw [sumInt_congr h1, sumInt_mul_left]; rfl
      have hP_bound : 2 * sumInt N (fun r => sumInt N (fun s => P_arr A r s * (zs r * zs s))) ≤
          2 * (Pmax * norm2 zs) := by
        have hpt : ∀ r s, 2 * (P_arr A r s * (zs r * zs s)) ≤
            sq (P_arr A r s) * (sq (zs r) + sq (zs s)) := by
          intro r s
          have ⟨ha1, ha2⟩ := int_abs_le_sq (P_arr A r s)
          have hsqnn := sq_pos (P_arr A r s)
          have ⟨ht1, ht2⟩ := two_mul_abs_le_sq_add (zs r) (zs s)
          by_cases hxy : 0 ≤ zs r * zs s
          · have hmul := Int.mul_le_mul_of_nonneg_right ha1 hxy
            have hmul2 := Int.mul_le_mul_of_nonneg_left ht1 hsqnn
            have e1 : sq (P_arr A r s) * (2 * (zs r * zs s)) = 2 * (sq (P_arr A r s) * (zs r * zs s)) := by ac_rfl
            unfold sq at *; omega
          · have hmul := Int.mul_le_mul_of_nonneg_right ha2 (by omega : 0 ≤ -(zs r * zs s))
            have hmul2 := Int.mul_le_mul_of_nonneg_left ht2 hsqnn
            have en1 : (-P_arr A r s) * (-(zs r * zs s)) = P_arr A r s * (zs r * zs s) := Int.neg_mul_neg _ _
            have en2 : sq (P_arr A r s) * (-(2 * (zs r * zs s))) = 2 * (sq (P_arr A r s) * (-(zs r * zs s))) := by
              rw [Int.mul_neg, Int.mul_neg, Int.mul_neg]
              have htmp : sq (P_arr A r s) * (2 * (zs r * zs s)) = 2 * (sq (P_arr A r s) * (zs r * zs s)) := by ac_rfl
              omega
            unfold sq at *; omega
        have hsum := sumInt_mono (fun r => sumInt_mono (fun s => hpt r s))
        have hL2 : sumInt N (fun r => sumInt N (fun s => 2 * (P_arr A r s * (zs r * zs s)))) =
            2 * sumInt N (fun r => sumInt N (fun s => P_arr A r s * (zs r * zs s))) := by
          rw [sumInt_congr (fun r => sumInt_mul_left 2 _), sumInt_mul_left]
        rw [hL2] at hsum
        have hPsym : ∀ r s, P_arr A r s = P_arr A s r := by
          intro r s; unfold P_arr m_arr
          have hm : sumInt (v + 2) (fun c => ind (A r c = A s c)) =
              sumInt (v + 2) (fun c => ind (A s c = A r c)) := by
            apply sumInt_congr; intro c; unfold ind
            by_cases h : A r c = A s c
            · simp [h]
            · have h' : A s c ≠ A r c := fun heq => h heq.symm; simp [h, h']
          have heq : (if r = s then (v : Int) else 0) = (if s = r then (v : Int) else 0) := by
            by_cases h : r = s
            · subst h; simp
            · have h' : s ≠ r := fun heq => h heq.symm; simp [h, h']
          rw [hm, heq]
        have hrhs : sumInt N (fun r => sumInt N (fun s => sq (P_arr A r s) * (sq (zs r) + sq (zs s)))) =
            2 * sumInt N (fun r => norm2 (P_arr A r) * sq (zs r)) := by
          simp only [Int.mul_add, sumInt_add]
          have hA : sumInt N (fun r => sumInt N (fun s => sq (P_arr A r s) * sq (zs r))) =
              sumInt N (fun r => norm2 (P_arr A r) * sq (zs r)) := by
            apply sumInt_congr; intro r; rw [sumInt_mul_right]; rfl
          have hB : sumInt N (fun r => sumInt N (fun s => sq (P_arr A r s) * sq (zs s))) =
              sumInt N (fun s => norm2 (P_arr A s) * sq (zs s)) := by
            rw [sumInt_swap]
            apply sumInt_congr; intro s
            rw [sumInt_mul_right]
            congr 1
            unfold norm2
            exact sumInt_congr (fun r => by rw [hPsym r s])
          rw [hA, hB]; omega
        rw [hrhs] at hsum
        have hle_Pmax : sumInt N (fun r => norm2 (P_arr A r) * sq (zs r)) ≤ Pmax * norm2 zs := by
          unfold norm2
          rw [← sumInt_mul_left]
          apply sumInt_mono; intro r
          rcases hS r with hr0 | hr1
          · have hz0 : zs r = 0 := by change S r * z r = 0; rw [hr0, Int.zero_mul]
            rw [hz0]; simp [sq]
          · exact Int.mul_le_mul_of_nonneg_right (hPmax r hr1) (sq_pos _)
        omega
      have hzs_le : norm2 zs ≤ norm2 z := by
        unfold norm2
        apply sumInt_mono; intro r
        rcases hS r with hr0 | hr1
        · change sq (S r * z r) ≤ sq (z r); rw [hr0, Int.zero_mul]; simp [sq]; exact sq_pos _
        · change sq (S r * z r) ≤ sq (z r); rw [hr1, Int.one_mul]; exact Int.le_refl _
      rw [hdiag_v]
      have hv2nn := int_sq_nonneg (v : Int)
      have hPmul := Int.mul_le_mul_of_nonneg_left (by omega : sumInt N (fun r => sumInt N (fun s => P_arr A r s * (zs r * zs s))) ≤ Pmax * norm2 zs) hv2nn
      have hzm := Int.mul_le_mul_of_nonneg_left hzs_le hCnn
      have hcomb : (v : Int) * (v : Int) * (Pmax * norm2 zs) + (v : Int) * (v : Int) * (v : Int) * norm2 zs =
          (v : Int) * (v : Int) * ((v : Int) + Pmax) * norm2 zs := by
        rw [Int.mul_add, Int.add_mul]; ac_rfl
      omega
    have hop := op_norm_transpose M ((v : Int) * (v : Int) * ((v : Int) + Pmax)) hCnn hMt dv
    -- Identify norm2 (product M dv) and norm2 dv with the double sums
    have hL : norm2 (product M dv) =
        sumInt N (fun r => S r * sq (sumInt (v + 2) (fun c => sumInt v (fun a =>
          ((v : Int) * B_arr A r c a - 1) * d c a)))) := by
      unfold norm2 product
      apply sumInt_congr; intro r
      have hprod : sumInt b (fun idx => M r idx * dv idx) =
          S r * sumInt k (fun c => sumInt v (fun a => ((v : Int) * B_arr A r c a - 1) * d c a)) := by
        rw [← hflat (fun c a => ((v : Int) * B_arr A r c a - 1) * d c a), ← sumInt_mul_left]
        apply sumInt_congr; intro idx; change S r * _ * _ = S r * (_ * _); ac_rfl
      rw [hprod]
      rcases hS r with hr0 | hr1
      · rw [hr0, Int.zero_mul, Int.zero_mul]; rfl
      · rw [hr1, Int.one_mul, Int.one_mul]
    have hR : norm2 dv = sumInt (v + 2) (fun c => sumInt v (fun a => sq (d c a))) := by
      unfold norm2
      exact hflat (fun c a => sq (d c a))
    rw [hL, hR] at hop
    exact hop

/-- Exact `||D_{:, I_0}||_F^2` bound for cutoff `den * exc ≤ num` (`0 ≤ num`, `0 < den`). -/
theorem D_frob_cutoff (num den : Int) (hnum : 0 ≤ num) (hden : 0 < den) :
    let E : Int := (N : Int) - (v : Int) * (v : Int)
    let inI0 : Fin (v + 2) → Fin v → Int := fun c a => if den * exc A c a ≤ num then 1 else 0
    den * sumInt (v + 2) (fun c2 => sumInt v (fun a2 => inI0 c2 a2 *
      sumInt (v + 2) (fun c1 => sumInt v (fun a1 => sq (D_arr A c1 a1 c2 a2))))) ≤
    ((v + 2 : Nat) : Int) * ((v + 2 : Nat) : Int) * E * num := by
  intro E inI0
  have h1 : ∀ c2 a2, den * (inI0 c2 a2 *
      sumInt (v + 2) (fun c1 => sumInt v (fun a1 => sq (D_arr A c1 a1 c2 a2)))) ≤
      ((v + 2 : Nat) : Int) * num * exc A c2 a2 := by
    intro c2 a2
    by_cases hcut : den * exc A c2 a2 ≤ num
    · have hin : inI0 c2 a2 = 1 := if_pos hcut
      rw [hin, Int.one_mul]
      have hcol : sumInt (v + 2) (fun c1 => sumInt v (fun a1 => sq (D_arr A c1 a1 c2 a2))) ≤
          exc A c2 a2 * (((v + 2 : Nat) : Int) * exc A c2 a2) := by
        rw [← sum_col_D A c2 a2, ← sumInt_mul_left]
        apply sumInt_mono; intro c1
        rw [← sumInt_mul_left]
        apply sumInt_mono; intro a1
        unfold sq
        have hnn := D_nonneg A hcov c1 c2 a1 a2
        have hle := D_le_exc_right A hcov c1 c2 a1 a2
        have hm := Int.mul_le_mul_of_nonneg_right hle hnn
        rw [Int.mul_comm] at hm
        exact hm
      have hm1 := Int.mul_le_mul_of_nonneg_left hcol (by omega : 0 ≤ den)
      have hm2 := Int.mul_le_mul_of_nonneg_right hcut
        (Int.mul_nonneg (by omega : 0 ≤ ((v + 2 : Nat) : Int)) (exc_nonneg A hcov c2 a2))
      have e1 : den * (exc A c2 a2 * (((v + 2 : Nat) : Int) * exc A c2 a2)) =
          (den * exc A c2 a2) * (((v + 2 : Nat) : Int) * exc A c2 a2) := by ac_rfl
      have e2 : num * (((v + 2 : Nat) : Int) * exc A c2 a2) =
          ((v + 2 : Nat) : Int) * num * exc A c2 a2 := by ac_rfl
      omega
    · have hin : inI0 c2 a2 = 0 := if_neg hcut
      rw [hin, Int.zero_mul, Int.mul_zero]
      exact Int.mul_nonneg (Int.mul_nonneg (by omega) hnum) (exc_nonneg A hcov c2 a2)
  have hsum : den * sumInt (v + 2) (fun c2 => sumInt v (fun a2 => inI0 c2 a2 *
      sumInt (v + 2) (fun c1 => sumInt v (fun a1 => sq (D_arr A c1 a1 c2 a2))))) ≤
      sumInt (v + 2) (fun c2 => sumInt v (fun a2 => ((v + 2 : Nat) : Int) * num * exc A c2 a2)) := by
    rw [← sumInt_mul_left]
    apply sumInt_mono; intro c2
    rw [← sumInt_mul_left]
    exact sumInt_mono (fun a2 => h1 c2 a2)
  have hrhs : sumInt (v + 2) (fun c2 => sumInt v (fun a2 => ((v + 2 : Nat) : Int) * num * exc A c2 a2)) =
      ((v + 2 : Nat) : Int) * ((v + 2 : Nat) : Int) * E * num := by
    have hcol : ∀ c2, sumInt v (fun a2 => ((v + 2 : Nat) : Int) * num * exc A c2 a2) =
        ((v + 2 : Nat) : Int) * num * E := by
      intro c2; rw [sumInt_mul_left, sum_exc_col]
    rw [sumInt_congr hcol, sumInt_const]; ac_rfl
  rw [hrhs] at hsum
  exact hsum

/-- Exact `∑_{I_0} exc^2` bound for cutoff `den * exc ≤ num`. -/
theorem exc_sq_cutoff (num den : Int) (hnum : 0 ≤ num) (_hden : 0 < den) :
    let E : Int := (N : Int) - (v : Int) * (v : Int)
    let inI0 : Fin (v + 2) → Fin v → Int := fun c a => if den * exc A c a ≤ num then 1 else 0
    den * sumInt (v + 2) (fun c => sumInt v (fun a => inI0 c a * sq (exc A c a))) ≤
      ((v + 2 : Nat) : Int) * E * num := by
  intro E inI0
  have h1 : ∀ c a, den * (inI0 c a * sq (exc A c a)) ≤ num * exc A c a := by
    intro c a
    by_cases hcut : den * exc A c a ≤ num
    · have hin : inI0 c a = 1 := if_pos hcut
      rw [hin, Int.one_mul]; unfold sq
      have e1 : den * (exc A c a * exc A c a) = (den * exc A c a) * exc A c a := by ac_rfl
      rw [e1]
      exact Int.mul_le_mul_of_nonneg_right hcut (exc_nonneg A hcov c a)
    · have hin : inI0 c a = 0 := if_neg hcut
      rw [hin, Int.zero_mul, Int.mul_zero]
      exact Int.mul_nonneg hnum (exc_nonneg A hcov c a)
  have hsum : den * sumInt (v + 2) (fun c => sumInt v (fun a => inI0 c a * sq (exc A c a))) ≤
      sumInt (v + 2) (fun c => sumInt v (fun a => num * exc A c a)) := by
    rw [← sumInt_mul_left]
    apply sumInt_mono; intro c
    rw [← sumInt_mul_left]
    exact sumInt_mono (fun a => h1 c a)
  have hrhs : sumInt (v + 2) (fun c => sumInt v (fun a => num * exc A c a)) =
      ((v + 2 : Nat) : Int) * E * num := by
    have hcol : ∀ c, sumInt v (fun a => num * exc A c a) = num * E := by
      intro c; rw [sumInt_mul_left, sum_exc_col]
    rw [sumInt_congr hcol, sumInt_const]; ac_rfl
  rw [hrhs] at hsum
  exact hsum

/-- Exact integer Section 1 bound on `∑_{r ∈ S, y ∈ I_0} Y_{ry}^2` via `v * Y = X_v D + k e`. -/
theorem Y_frob_cutoff (S : Fin N → Int) (hS : ∀ r, S r = 0 ∨ S r = 1) (Pmax : Int)
    (hPmax : ∀ r, S r = 1 → norm2 (P_arr A r) ≤ Pmax) (hPnn : 0 ≤ Pmax)
    (num den : Int) (hnum : 0 ≤ num) (hden : 0 < den) :
    let E : Int := (N : Int) - (v : Int) * (v : Int)
    let kI : Int := ((v + 2 : Nat) : Int)
    let inI0 : Fin (v + 2) → Fin v → Int := fun c a => if den * exc A c a ≤ num then 1 else 0
    den * ((v : Int) * (v : Int)) *
      sumInt N (fun r => S r * sumInt (v + 2) (fun c2 => sumInt v (fun a2 =>
        inI0 c2 a2 * sq (Y_arr A r c2 a2)))) ≤
    2 * ((v : Int) * (v : Int) * ((v : Int) + Pmax)) * (kI * kI * E * num) +
    2 * (N : Int) * (kI * kI) * (kI * E * num) := by
  intro E kI inI0
  -- Identity: v * Y_arr A r c2 a2 = (X_v D)_{r,(c2,a2)} + k * exc A c2 a2
  have hvY : ∀ r c2 a2, (v : Int) * Y_arr A r c2 a2 =
      sumInt (v + 2) (fun c1 => sumInt v (fun a1 =>
        ((v : Int) * B_arr A r c1 a1 - 1) * D_arr A c1 a1 c2 a2)) +
      kI * exc A c2 a2 := by
    intro r c2 a2
    have hexp : ∀ c1 a1, ((v : Int) * B_arr A r c1 a1 - 1) * D_arr A c1 a1 c2 a2 =
        (v : Int) * (B_arr A r c1 a1 * D_arr A c1 a1 c2 a2) - D_arr A c1 a1 c2 a2 := by
      intro c1 a1; rw [Int.sub_mul, Int.one_mul]; ac_rfl
    rw [sumInt_congr (fun c1 => sumInt_congr (fun a1 => hexp c1 a1))]
    simp only [sumInt_sub, sumInt_mul_left]
    rw [sum_col_D A c2 a2]
    change (v : Int) * Y_arr A r c2 a2 = (v : Int) * Y_arr A r c2 a2 - kI * exc A c2 a2 + kI * exc A c2 a2
    omega
  -- Pointwise (a + b)^2 ≤ 2 a^2 + 2 b^2
  have hsq2 : ∀ x y : Int, sq (x + y) ≤ 2 * sq x + 2 * sq y := by
    intro x y; unfold sq
    have h := int_sq_nonneg (x - y)
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at h
    have hc : y * x = x * y := Int.mul_comm _ _
    omega
  have hSnn : ∀ r, 0 ≤ S r := fun r => by rcases hS r with h | h <;> omega
  have hSle1 : ∀ r, S r ≤ 1 := fun r => by rcases hS r with h | h <;> omega
  have hI0nn : ∀ c a, 0 ≤ inI0 c a := fun c a => by
    change 0 ≤ if den * exc A c a ≤ num then 1 else 0; split <;> omega
  -- Swap sum over r and (c2, a2)
  have hsplit : ((v : Int) * (v : Int)) *
      sumInt N (fun r => S r * sumInt (v + 2) (fun c2 => sumInt v (fun a2 =>
        inI0 c2 a2 * sq (Y_arr A r c2 a2)))) ≤
      2 * sumInt (v + 2) (fun c2 => sumInt v (fun a2 => inI0 c2 a2 *
        sumInt N (fun r => S r * sq (sumInt (v + 2) (fun c1 => sumInt v (fun a1 =>
          ((v : Int) * B_arr A r c1 a1 - 1) * D_arr A c1 a1 c2 a2)))))) +
      2 * (N : Int) * (kI * kI) *
        sumInt (v + 2) (fun c2 => sumInt v (fun a2 => inI0 c2 a2 * sq (exc A c2 a2))) := by
    -- Move v^2 inside
    have hL : ((v : Int) * (v : Int)) *
        sumInt N (fun r => S r * sumInt (v + 2) (fun c2 => sumInt v (fun a2 =>
          inI0 c2 a2 * sq (Y_arr A r c2 a2)))) =
        sumInt (v + 2) (fun c2 => sumInt v (fun a2 => inI0 c2 a2 *
          sumInt N (fun r => S r * sq ((v : Int) * Y_arr A r c2 a2)))) := by
      have h1 : ∀ r, ((v : Int) * (v : Int)) * (S r * sumInt (v + 2) (fun c2 => sumInt v (fun a2 =>
          inI0 c2 a2 * sq (Y_arr A r c2 a2)))) =
          sumInt (v + 2) (fun c2 => sumInt v (fun a2 =>
            inI0 c2 a2 * (S r * sq ((v : Int) * Y_arr A r c2 a2)))) := by
        intro r
        rw [← sumInt_mul_left, ← sumInt_mul_left]
        apply sumInt_congr; intro c2
        rw [← sumInt_mul_left, ← sumInt_mul_left]
        apply sumInt_congr; intro a2
        unfold sq; ac_rfl
      rw [← sumInt_mul_left, sumInt_congr h1, sumInt_swap]
      apply sumInt_congr; intro c2
      rw [sumInt_swap]
      apply sumInt_congr; intro a2
      rw [sumInt_mul_left]
    rw [hL]
    have hpt : ∀ c2 a2, inI0 c2 a2 * sumInt N (fun r => S r * sq ((v : Int) * Y_arr A r c2 a2)) ≤
        2 * (inI0 c2 a2 * sumInt N (fun r => S r * sq (sumInt (v + 2) (fun c1 => sumInt v (fun a1 =>
          ((v : Int) * B_arr A r c1 a1 - 1) * D_arr A c1 a1 c2 a2))))) +
        2 * (N : Int) * (kI * kI) * (inI0 c2 a2 * sq (exc A c2 a2)) := by
      intro c2 a2
      have hr : sumInt N (fun r => S r * sq ((v : Int) * Y_arr A r c2 a2)) ≤
          2 * sumInt N (fun r => S r * sq (sumInt (v + 2) (fun c1 => sumInt v (fun a1 =>
            ((v : Int) * B_arr A r c1 a1 - 1) * D_arr A c1 a1 c2 a2)))) +
          2 * (N : Int) * (kI * kI) * sq (exc A c2 a2) := by
        have hstep : ∀ r, S r * sq ((v : Int) * Y_arr A r c2 a2) ≤
            2 * (S r * sq (sumInt (v + 2) (fun c1 => sumInt v (fun a1 =>
              ((v : Int) * B_arr A r c1 a1 - 1) * D_arr A c1 a1 c2 a2)))) +
            2 * (kI * kI * sq (exc A c2 a2)) := by
          intro r
          rw [hvY r c2 a2]
          have h2 := Int.mul_le_mul_of_nonneg_left
            (hsq2 (sumInt (v + 2) (fun c1 => sumInt v (fun a1 => ((v : Int) * B_arr A r c1 a1 - 1) * D_arr A c1 a1 c2 a2)))
              (kI * exc A c2 a2)) (hSnn r)
          rw [Int.mul_add] at h2
          have e1 : S r * (2 * sq (sumInt (v + 2) (fun c1 => sumInt v (fun a1 =>
              ((v : Int) * B_arr A r c1 a1 - 1) * D_arr A c1 a1 c2 a2)))) =
              2 * (S r * sq (sumInt (v + 2) (fun c1 => sumInt v (fun a1 =>
                ((v : Int) * B_arr A r c1 a1 - 1) * D_arr A c1 a1 c2 a2)))) := by ac_rfl
          have e2 : sq (kI * exc A c2 a2) = kI * kI * sq (exc A c2 a2) := by unfold sq; ac_rfl
          have hS2 : S r * (2 * (kI * kI * sq (exc A c2 a2))) ≤ 2 * (kI * kI * sq (exc A c2 a2)) := by
            have hnn : 0 ≤ 2 * (kI * kI * sq (exc A c2 a2)) :=
              Int.mul_nonneg (by omega) (Int.mul_nonneg (int_sq_nonneg kI) (sq_pos _))
            have hm := Int.mul_le_mul_of_nonneg_right (hSle1 r) hnn
            omega
          rw [e1, e2] at h2
          omega
        have hs := sumInt_mono hstep
        rw [sumInt_add, sumInt_mul_left, sumInt_const] at hs
        have eN : (N : Int) * (2 * (kI * kI * sq (exc A c2 a2))) =
            2 * (N : Int) * (kI * kI) * sq (exc A c2 a2) := by ac_rfl
        omega
      have hm := Int.mul_le_mul_of_nonneg_left hr (hI0nn c2 a2)
      rw [Int.mul_add] at hm
      have eA : inI0 c2 a2 * (2 * sumInt N (fun r => S r * sq (sumInt (v + 2) (fun c1 => sumInt v (fun a1 =>
          ((v : Int) * B_arr A r c1 a1 - 1) * D_arr A c1 a1 c2 a2))))) =
          2 * (inI0 c2 a2 * sumInt N (fun r => S r * sq (sumInt (v + 2) (fun c1 => sumInt v (fun a1 =>
            ((v : Int) * B_arr A r c1 a1 - 1) * D_arr A c1 a1 c2 a2))))) := by ac_rfl
      have eB : inI0 c2 a2 * (2 * (N : Int) * (kI * kI) * sq (exc A c2 a2)) =
          2 * (N : Int) * (kI * kI) * (inI0 c2 a2 * sq (exc A c2 a2)) := by ac_rfl
      omega
    have htot := sumInt_mono (fun c2 => sumInt_mono (fun a2 => hpt c2 a2))
    simp only [sumInt_add, sumInt_mul_left] at htot
    exact htot
  -- Apply Xv_op_bound to each column (c2, a2)
  have hop_sum : sumInt (v + 2) (fun c2 => sumInt v (fun a2 => inI0 c2 a2 *
      sumInt N (fun r => S r * sq (sumInt (v + 2) (fun c1 => sumInt v (fun a1 =>
        ((v : Int) * B_arr A r c1 a1 - 1) * D_arr A c1 a1 c2 a2)))))) ≤
      ((v : Int) * (v : Int) * ((v : Int) + Pmax)) *
      sumInt (v + 2) (fun c2 => sumInt v (fun a2 => inI0 c2 a2 *
        sumInt (v + 2) (fun c1 => sumInt v (fun a1 => sq (D_arr A c1 a1 c2 a2))))) := by
    rw [← sumInt_mul_left]
    apply sumInt_mono; intro c2
    rw [← sumInt_mul_left]
    apply sumInt_mono; intro a2
    have hc := Xv_op_bound A hcov S hS Pmax hPmax hPnn (fun c1 a1 => D_arr A c1 a1 c2 a2)
    have hm := Int.mul_le_mul_of_nonneg_left hc (hI0nn c2 a2)
    have eR : inI0 c2 a2 * (((v : Int) * (v : Int) * ((v : Int) + Pmax)) *
        sumInt (v + 2) (fun c1 => sumInt v (fun a1 => sq (D_arr A c1 a1 c2 a2)))) =
        ((v : Int) * (v : Int) * ((v : Int) + Pmax)) *
        (inI0 c2 a2 * sumInt (v + 2) (fun c1 => sumInt v (fun a1 => sq (D_arr A c1 a1 c2 a2)))) := by ac_rfl
    omega
  -- Multiply by den > 0 and plug in D_frob_cutoff and exc_sq_cutoff
  have h1 := Int.mul_le_mul_of_nonneg_left hsplit (by omega : 0 ≤ den)
  have h2 := Int.mul_le_mul_of_nonneg_left hop_sum (by omega : 0 ≤ 2 * den)
  have hD := Int.mul_le_mul_of_nonneg_left (D_frob_cutoff A hcov num den hnum hden)
    (Int.mul_nonneg (by omega : (0 : Int) ≤ 2) (Int.mul_nonneg (int_sq_nonneg (v : Int)) (by omega : 0 ≤ (v : Int) + Pmax)))
  have hE := Int.mul_le_mul_of_nonneg_left (exc_sq_cutoff A hcov num den hnum hden)
    (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 2) (by omega : 0 ≤ (N : Int))) (int_sq_nonneg kI))
  have eL : den * ((v : Int) * (v : Int)) *
      sumInt N (fun r => S r * sumInt (v + 2) (fun c2 => sumInt v (fun a2 =>
        inI0 c2 a2 * sq (Y_arr A r c2 a2)))) =
      den * (((v : Int) * (v : Int)) *
        sumInt N (fun r => S r * sumInt (v + 2) (fun c2 => sumInt v (fun a2 =>
          inI0 c2 a2 * sq (Y_arr A r c2 a2))))) := by ac_rfl
  rw [eL]
  rw [Int.mul_add] at h1
  have eA1 : den * (2 * sumInt (v + 2) (fun c2 => sumInt v (fun a2 => inI0 c2 a2 *
      sumInt N (fun r => S r * sq (sumInt (v + 2) (fun c1 => sumInt v (fun a1 =>
        ((v : Int) * B_arr A r c1 a1 - 1) * D_arr A c1 a1 c2 a2))))))) =
      2 * den * sumInt (v + 2) (fun c2 => sumInt v (fun a2 => inI0 c2 a2 *
        sumInt N (fun r => S r * sq (sumInt (v + 2) (fun c1 => sumInt v (fun a1 =>
          ((v : Int) * B_arr A r c1 a1 - 1) * D_arr A c1 a1 c2 a2)))))) := by ac_rfl
  have eA2 : 2 * den * (((v : Int) * (v : Int) * ((v : Int) + Pmax)) *
      sumInt (v + 2) (fun c2 => sumInt v (fun a2 => inI0 c2 a2 *
        sumInt (v + 2) (fun c1 => sumInt v (fun a1 => sq (D_arr A c1 a1 c2 a2)))))) =
      2 * ((v : Int) * (v : Int) * ((v : Int) + Pmax)) *
      (den * sumInt (v + 2) (fun c2 => sumInt v (fun a2 => inI0 c2 a2 *
        sumInt (v + 2) (fun c1 => sumInt v (fun a1 => sq (D_arr A c1 a1 c2 a2)))))) := by ac_rfl
  have eB1 : den * (2 * (N : Int) * (kI * kI) *
      sumInt (v + 2) (fun c2 => sumInt v (fun a2 => inI0 c2 a2 * sq (exc A c2 a2)))) =
      2 * (N : Int) * (kI * kI) *
      (den * sumInt (v + 2) (fun c2 => sumInt v (fun a2 => inI0 c2 a2 * sq (exc A c2 a2)))) := by ac_rfl
  dsimp only [E, kI, inI0] at *
  omega

end CoverageBasics

/-! ## Section 1: Explicit Typical Sets G_0, G and Retention Bound `10 * |G| ≥ 9 * N` -/

section TypicalRows
variable (p : Params) (A : Fin p.N → Fin (p.v + 2) → Fin p.v) (hcov : IsCoveringArray A)

def inG0 (r : Fin p.N) : Prop :=
  h_arr A r ≤ (p.L : Int) ^ 2 * ((p.q : Int) ^ 2) ∧
  b_scaled A r ≤ cellDenom A * ((p.L : Int) ^ 2 * ((p.q : Int) ^ 2))

instance (r : Fin p.N) : Decidable (inG0 p A r) :=
  inferInstanceAs (Decidable (_ ∧ _))

def G0_ind (r : Fin p.N) : Int := if inG0 p A r then 1 else 0

def Y_sq_cutoff (num den : Int) (r : Fin p.N) : Int :=
  sumInt (p.v + 2) (fun c => sumInt p.v (fun a =>
    (if den * exc A c a ≤ num then (1 : Int) else 0) * sq (Y_arr A r c a)))

def inG (r : Fin p.N) : Prop :=
  inG0 p A r ∧
  (p.L : Int) ^ 2200 * Y_sq_cutoff p A (p.q : Int) ((p.L : Int) ^ 2200) r ≤
    (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) ∧
  Y_sq_cutoff p A ((p.L : Int) ^ 22 * (p.q : Int)) 1 r ≤
    (p.L : Int) ^ 32 * ((p.v : Int) * (p.v : Int)) ∧
  Y_sq_cutoff p A ((p.L : Int) ^ 80 * (p.q : Int)) 1 r ≤
    (p.L : Int) ^ 90 * ((p.v : Int) * (p.v : Int))

instance (r : Fin p.N) : Decidable (inG p A r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def G_ind (r : Fin p.N) : Int := if inG p A r then 1 else 0

/-- On `G_0`, `R_arr A r ≤ L^2 * q^2 + L^3 * q^3`. -/
theorem R_bound_on_G0 (r : Fin p.N) (hr : inG0 p A r) :
    R_arr A r ≤ (p.L : Int) ^ 2 * (p.q : Int) ^ 2 + (p.L : Int) ^ 3 * (p.q : Int) ^ 3 := by
  let Lq2 : Int := (p.L : Int) ^ 2 * (p.q : Int) ^ 2
  let Lq3 : Int := (p.L : Int) ^ 3 * (p.q : Int) ^ 3
  have hLpos : (0 : Int) < p.L := by have := p.L_pos; omega
  have hqpos : (0 : Int) < p.q := by have := p.q_pos; omega
  have hLq2_nn : 0 ≤ Lq2 := Int.mul_nonneg (int_pow_nonneg (by omega) 2) (int_pow_nonneg (by omega) 2)
  have hLq3_nn : 0 ≤ Lq3 := Int.mul_nonneg (int_pow_nonneg (by omega) 3) (int_pow_nonneg (by omega) 3)
  have hWpos : 0 < cellDenom A := cellDenom_pos A hcov
  have hRnn : 0 ≤ R_arr A r := by
    unfold R_arr
    apply sumInt_nonneg; intro c1
    apply sumInt_nonneg; intro c2
    by_cases hc : c1 = c2
    · rw [if_pos hc]; exact Int.le_refl 0
    · rw [if_neg hc]; have := cell_ge_one A hcov c1 c2 hc (A r c1) (A r c2); omega
  have hsq := R_sq_le_b_scaled A hcov r
  have hh_sq : sq (h_arr A r) ≤ Lq2 * Lq2 :=
    Int.mul_le_mul hr.1 hr.1 (h_nonneg A hcov r) hLq2_nn
  have hbr : b_scaled A r * (R_arr A r + sq (h_arr A r)) ≤
      (cellDenom A * Lq2) * (R_arr A r + Lq2 * Lq2) :=
    Int.mul_le_mul hr.2 (by omega) (by have := sq_pos (h_arr A r); omega)
      (Int.mul_nonneg (by omega) hLq2_nn)
  have hW_R2 : cellDenom A * sq (R_arr A r) ≤ cellDenom A * (Lq2 * (R_arr A r + Lq2 * Lq2)) := by
    have e1 : (cellDenom A * Lq2) * (R_arr A r + Lq2 * Lq2) =
        cellDenom A * (Lq2 * (R_arr A r + Lq2 * Lq2)) := by ac_rfl
    omega
  have hR2 : R_arr A r * R_arr A r ≤ Lq2 * (R_arr A r + Lq2 * Lq2) :=
    Int.le_of_mul_le_mul_left hW_R2 hWpos
  -- Note Lq2^3 = (L^2 q^2)^3 = (L^3 q^3)^2 = Lq3^2.
  have hcube : Lq2 * (Lq2 * Lq2) = Lq3 * Lq3 := by
    change ((p.L : Int) ^ 2 * (p.q : Int) ^ 2) * (((p.L : Int) ^ 2 * (p.q : Int) ^ 2) *
      ((p.L : Int) ^ 2 * (p.q : Int) ^ 2)) =
      ((p.L : Int) ^ 3 * (p.q : Int) ^ 3) * ((p.L : Int) ^ 3 * (p.q : Int) ^ 3)
    simp only [Int.pow_succ, int_pow_zero, Int.one_mul]; ac_rfl
  by_cases hle : R_arr A r ≤ Lq2 + Lq3
  · exact hle
  · exfalso
    -- If R > Lq2 + Lq3, then R * (R - Lq2) > (Lq2 + Lq3) * Lq3 = Lq2 * Lq3 + Lq3^2 ≥ Lq3^2 = Lq2^3
    have hgt1 : Lq2 + Lq3 < R_arr A r := by omega
    have hgt2 : Lq3 < R_arr A r - Lq2 := by omega
    have hprod : (Lq2 + Lq3) * Lq3 < R_arr A r * (R_arr A r - Lq2) := by
      have hLq3pos : 0 < Lq3 := Int.mul_pos (int_pow_pos hLpos 3) (int_pow_pos hqpos 3)
      have hm1 := Int.mul_lt_mul_of_pos_right hgt1 hLq3pos
      have hm2 := Int.mul_lt_mul_of_pos_left hgt2 (by omega : 0 < R_arr A r)
      omega
    rw [Int.mul_sub] at hprod
    rw [Int.mul_add, hcube] at hR2
    rw [Int.add_mul] at hprod
    have hnn := Int.mul_nonneg hLq2_nn hLq3_nn
    have hcomm : R_arr A r * Lq2 = Lq2 * R_arr A r := Int.mul_comm _ _
    omega

/-- On `G_0`, `norm2 (P_arr A r) ≤ L^4 * v` (with room to spare!). -/
theorem P_norm2_on_G0 (r : Fin p.N) (hr : inG0 p A r) :
    norm2 (P_arr A r) ≤ (p.L : Int) ^ 4 * (p.v : Int) := by
  rw [eq1c_sum_sq_P]
  have hR := R_bound_on_G0 p A hcov r hr
  have hh := h_nonneg A hcov r
  have hE_nat := p.E_le_two_L_q2
  have hE_int : (p.N : Int) - (p.v : Int) * (p.v : Int) ≤ 2 * (p.L : Int) * (p.q : Int) ^ 2 := by
    have hN : (p.N : Int) = (p.v : Int) * (p.v : Int) + (p.E : Int) := by
      have := p.hv_le_N; unfold Params.E; omega
    have hE2 : (p.E : Int) ≤ 2 * (p.L : Int) * (p.q : Int) ^ 2 := by
      have hcast : ((2 * p.L * p.q ^ 2 : Nat) : Int) = 2 * (p.L : Int) * (p.q : Int) ^ 2 := by
        simp [Nat.pow_succ, Int.pow_succ, int_pow_zero]
      omega
    omega
  have hq3 : (p.q : Int) ^ 3 ≤ (p.v : Int) := by
    have h := p.q3_le_v
    have hc : ((p.q ^ 3 : Nat) : Int) = (p.q : Int) ^ 3 := by
      simp [Nat.pow_succ, Int.pow_succ, int_pow_zero]
    omega
  have hL : 1000 ≤ (p.L : Int) := by have := p.hL; omega
  have hq : 1000 ≤ (p.q : Int) := by
    have h1 := p.L100000_le_q
    have h2 : p.L ≤ p.L ^ 100000 := by simpa using p.L_pow_mono (m := 1) (n := 100000) (by decide)
    have := p.hL; omega
  have hq2_le_q3 : (p.q : Int) ^ 2 ≤ (p.q : Int) ^ 3 := by
    have hp : (p.q : Int) ^ 3 = (p.q : Int) ^ 2 * (p.q : Int) := Int.pow_succ _ 2
    rw [hp]
    have := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ p.q) (int_pow_nonneg (by omega : (0 : Int) ≤ p.q) 2)
    omega
  have hL2_le_L3 : (p.L : Int) ^ 2 ≤ (p.L : Int) ^ 3 := by
    have hp : (p.L : Int) ^ 3 = (p.L : Int) ^ 2 * (p.L : Int) := Int.pow_succ _ 2
    rw [hp]
    have := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ p.L) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 2)
    omega
  have hL_le_L2 : (p.L : Int) ≤ (p.L : Int) ^ 2 := by
    have hp : (p.L : Int) ^ 2 = (p.L : Int) * (p.L : Int) := by simp [Int.pow_succ, int_pow_zero]
    rw [hp]
    have := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ p.L) (by omega : 0 ≤ (p.L : Int))
    omega
  have h1 : (p.L : Int) ^ 3 * (p.q : Int) ^ 3 ≤ (p.L : Int) ^ 3 * (p.v : Int) :=
    Int.mul_le_mul_of_nonneg_left hq3 (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 3)
  have h2 : (p.L : Int) ^ 2 * (p.q : Int) ^ 2 ≤ (p.L : Int) ^ 3 * (p.v : Int) :=
    Int.le_trans (Int.mul_le_mul hL2_le_L3 hq2_le_q3 (int_pow_nonneg (by omega : (0 : Int) ≤ p.q) 2) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 3)) h1
  have h3 : 2 * (p.L : Int) * (p.q : Int) ^ 2 ≤ 2 * ((p.L : Int) ^ 3 * (p.v : Int)) := by
    have hL13 : (p.L : Int) ≤ (p.L : Int) ^ 3 := Int.le_trans hL_le_L2 hL2_le_L3
    have hm := Int.mul_le_mul hL13 (Int.le_trans hq2_le_q3 hq3) (int_pow_nonneg (by omega : (0 : Int) ≤ p.q) 2) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 3)
    have e1 : 2 * (p.L : Int) * (p.q : Int) ^ 2 = 2 * ((p.L : Int) * (p.q : Int) ^ 2) := by ac_rfl
    omega
  have h4 : 4 * ((p.L : Int) ^ 3 * (p.v : Int)) ≤ (p.L : Int) ^ 4 * (p.v : Int) := by
    have hp : (p.L : Int) ^ 4 = (p.L : Int) ^ 3 * (p.L : Int) := Int.pow_succ _ 3
    rw [hp]
    have hL4 : 4 * (p.L : Int) ^ 3 ≤ (p.L : Int) ^ 3 * (p.L : Int) := by
      have hm := Int.mul_le_mul_of_nonneg_left (by omega : (4 : Int) ≤ p.L) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 3)
      rw [Int.mul_comm] at hm; omega
    have hm := Int.mul_le_mul_of_nonneg_right hL4 (by omega : 0 ≤ (p.v : Int))
    have e1 : 4 * ((p.L : Int) ^ 3 * (p.v : Int)) = 4 * (p.L : Int) ^ 3 * (p.v : Int) := by ac_rfl
    omega
  have hv2 : 2 ≤ (p.v : Int) := by
    have := Int.le_trans hq2_le_q3 hq3
    have := int_pow_pos (by omega : (0 : Int) < p.q) 2
    have hq2 : 1000 * 1000 ≤ (p.q : Int) * (p.q : Int) := Int.mul_le_mul hq hq (by omega) (by omega)
    have hp2 : (p.q : Int) ^ 2 = (p.q : Int) * (p.q : Int) := by simp [Int.pow_succ, int_pow_zero]
    omega
  omega

/-- Simplified Section 1 `Y_frob_cutoff` under `Params`:
    `q * den * ∑_{r ∈ G_0} Y_sq_cutoff(num, den, r) ≤ 64 * L^5 * N * v^2 * num`. -/
theorem Y_sum_on_G0 (num den : Int) (hnum : 0 ≤ num) (hden : 0 < den) :
    (p.q : Int) * den * sumInt p.N (fun r => G0_ind p A r * Y_sq_cutoff p A num den r) ≤
      64 * (p.L : Int) ^ 5 * (p.N : Int) * ((p.v : Int) * (p.v : Int)) * num := by
  have hS : ∀ r, G0_ind p A r = 0 ∨ G0_ind p A r = 1 := fun r => by
    unfold G0_ind; split <;> simp
  have hPmax : ∀ r, G0_ind p A r = 1 → norm2 (P_arr A r) ≤ (p.L : Int) ^ 4 * (p.v : Int) := by
    intro r hr; unfold G0_ind at hr
    by_cases h : inG0 p A r
    · exact P_norm2_on_G0 p A hcov r h
    · simp [h] at hr
  have hLpos : (0 : Int) < p.L := by have := p.L_pos; omega
  have hvpos : (0 : Int) < p.v := by have := p.v_pos; omega
  have hqpos : (0 : Int) < p.q := by have := p.q_pos; omega
  have hNpos : (0 : Int) < p.N := by have := p.N_pos; omega
  have hPnn : 0 ≤ (p.L : Int) ^ 4 * (p.v : Int) :=
    Int.mul_nonneg (int_pow_nonneg (by omega) 4) (by omega)
  have hY := Y_frob_cutoff A hcov (G0_ind p A) hS ((p.L : Int) ^ 4 * (p.v : Int)) hPmax hPnn num den hnum hden
  -- Cancel v^2 > 0 after multiplying by q > 0
  have hYq := Int.mul_le_mul_of_nonneg_left hY (by omega : 0 ≤ (p.q : Int))
  -- Bounds: kI ≤ 2v, E ≤ 2 L q^2, v + Pmax ≤ 2 L^4 v, v^2 ≤ N, q^3 ≤ v
  have hkI : ((p.v + 2 : Nat) : Int) ≤ 2 * (p.v : Int) := by
    have := p.k_le_two_v; unfold Params.k at this; omega
  have hkInn : (0 : Int) ≤ ((p.v + 2 : Nat) : Int) := by omega
  have hEnn : 0 ≤ (p.N : Int) - (p.v : Int) * (p.v : Int) := by
    have := p.hv_le_N
    have _hc : ((p.v * p.v : Nat) : Int) = (p.v : Int) * (p.v : Int) := by simp
    omega
  have hE_ub : (p.N : Int) - (p.v : Int) * (p.v : Int) ≤ 2 * (p.L : Int) * (p.q : Int) ^ 2 := by
    have h1 := p.E_le_two_L_q2
    have hN : (p.N : Int) = (p.v : Int) * (p.v : Int) + (p.E : Int) := by
      have := p.hv_le_N; unfold Params.E; omega
    have hc : ((2 * p.L * p.q ^ 2 : Nat) : Int) = 2 * (p.L : Int) * (p.q : Int) ^ 2 := by
      simp [Nat.pow_succ, Int.pow_succ, int_pow_zero]
    omega
  have hq3_le_v : (p.q : Int) * (p.q : Int) ^ 2 ≤ (p.v : Int) := by
    have h1 := p.q3_le_v
    have hc : ((p.q ^ 3 : Nat) : Int) = (p.q : Int) * (p.q : Int) ^ 2 := by
      simp [Nat.pow_succ, Int.pow_succ, int_pow_zero]; ac_rfl
    omega
  have hv2_le_N : (p.v : Int) * (p.v : Int) ≤ (p.N : Int) := by
    have := p.hv_le_N
    have _hc : ((p.v * p.v : Nat) : Int) = (p.v : Int) * (p.v : Int) := by simp
    omega
  have hqE : (p.q : Int) * ((p.N : Int) - (p.v : Int) * (p.v : Int)) ≤ 2 * (p.L : Int) * (p.v : Int) := by
    have hm := Int.mul_le_mul_of_nonneg_left hE_ub (by omega : 0 ≤ (p.q : Int))
    have e1 : (p.q : Int) * (2 * (p.L : Int) * (p.q : Int) ^ 2) =
        2 * (p.L : Int) * ((p.q : Int) * (p.q : Int) ^ 2) := by ac_rfl
    have hm2 := Int.mul_le_mul_of_nonneg_left hq3_le_v (by omega : 0 ≤ 2 * (p.L : Int))
    omega
  have hk2 : ((p.v + 2 : Nat) : Int) * ((p.v + 2 : Nat) : Int) ≤ 4 * ((p.v : Int) * (p.v : Int)) := by
    have hm := Int.mul_le_mul hkI hkI hkInn (by omega)
    have e1 : 2 * (p.v : Int) * (2 * (p.v : Int)) = 4 * ((p.v : Int) * (p.v : Int)) := by
      have : 2 * (p.v : Int) * (2 * (p.v : Int)) = (2 * 2) * ((p.v : Int) * (p.v : Int)) := by ac_rfl
      rw [this]; rfl
    omega
  have hk3 : ((p.v + 2 : Nat) : Int) * ((p.v + 2 : Nat) : Int) * ((p.v + 2 : Nat) : Int) ≤
      8 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by
    have hm := Int.mul_le_mul hk2 hkI hkInn (Int.mul_nonneg (by omega) (int_sq_nonneg (p.v : Int)))
    have e1 : 4 * ((p.v : Int) * (p.v : Int)) * (2 * (p.v : Int)) =
        8 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by
      have : 4 * ((p.v : Int) * (p.v : Int)) * (2 * (p.v : Int)) =
          (4 * 2) * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by ac_rfl
      rw [this]; rfl
    omega
  have hvp : (p.v : Int) + (p.L : Int) ^ 4 * (p.v : Int) ≤ 2 * (p.L : Int) ^ 4 * (p.v : Int) := by
    have hL4 : 1 ≤ (p.L : Int) ^ 4 := by
      have := p.L_pow_ge_one 4
      have hc : ((p.L ^ 4 : Nat) : Int) = (p.L : Int) ^ 4 := by simp [Nat.pow_succ, Int.pow_succ, int_pow_zero]
      omega
    have hm := Int.mul_le_mul_of_nonneg_right hL4 (by omega : 0 ≤ (p.v : Int))
    have e1 : 2 * (p.L : Int) ^ 4 * (p.v : Int) = (p.L : Int) ^ 4 * (p.v : Int) + (p.L : Int) ^ 4 * (p.v : Int) := by
      have h2 : (2 : Int) = 1 + 1 := rfl
      rw [h2, Int.add_mul, Int.one_mul, Int.add_mul]
    omega
  -- Term 1 * q ≤ 32 * L^5 * N * v^4 * num
  have hT1 : (p.q : Int) * (2 * ((p.v : Int) * (p.v : Int) * ((p.v : Int) + (p.L : Int) ^ 4 * (p.v : Int))) *
      (((p.v + 2 : Nat) : Int) * ((p.v + 2 : Nat) : Int) * ((p.N : Int) - (p.v : Int) * (p.v : Int)) * num)) ≤
      32 * (p.L : Int) ^ 5 * (p.N : Int) * ((p.v : Int) * (p.v : Int) * ((p.v : Int) * (p.v : Int))) * num := by
    have h1 := Int.mul_le_mul_of_nonneg_left hvp (Int.mul_nonneg (by omega : (0 : Int) ≤ 2) (int_sq_nonneg (p.v : Int)))
    have h2 := Int.mul_le_mul hk2 hqE (Int.mul_nonneg (by omega) hEnn) (Int.mul_nonneg (by omega) (int_sq_nonneg (p.v : Int)))
    have h12 := Int.mul_le_mul h1 h2
      (Int.mul_nonneg (Int.mul_nonneg hkInn hkInn) (Int.mul_nonneg (by omega) hEnn))
      (Int.mul_nonneg (Int.mul_nonneg (by omega) (int_sq_nonneg (p.v : Int))) (Int.mul_nonneg (Int.mul_nonneg (by omega) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 4)) (by omega)))
    have h12n := Int.mul_le_mul_of_nonneg_right h12 hnum
    have hL5 : (p.L : Int) ^ 4 * (p.L : Int) = (p.L : Int) ^ 5 := (Int.pow_succ (p.L : Int) 4).symm
    have hNstep : 32 * (p.L : Int) ^ 5 * ((p.v : Int) * (p.v : Int)) *
        ((p.v : Int) * (p.v : Int) * ((p.v : Int) * (p.v : Int))) * num ≤
        32 * (p.L : Int) ^ 5 * (p.N : Int) *
        ((p.v : Int) * (p.v : Int) * ((p.v : Int) * (p.v : Int))) * num := by
      have hm1 := Int.mul_le_mul_of_nonneg_left hv2_le_N (Int.mul_nonneg (by omega : (0 : Int) ≤ 32) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 5))
      have hm2 := Int.mul_le_mul_of_nonneg_right hm1 (Int.mul_nonneg (Int.mul_nonneg (int_sq_nonneg (p.v : Int)) (int_sq_nonneg (p.v : Int))) hnum)
      have eA : 32 * (p.L : Int) ^ 5 * ((p.v : Int) * (p.v : Int)) *
          ((p.v : Int) * (p.v : Int) * ((p.v : Int) * (p.v : Int))) * num =
          32 * (p.L : Int) ^ 5 * ((p.v : Int) * (p.v : Int)) *
          (((p.v : Int) * (p.v : Int) * ((p.v : Int) * (p.v : Int))) * num) := by ac_rfl
      have eB : 32 * (p.L : Int) ^ 5 * (p.N : Int) *
          ((p.v : Int) * (p.v : Int) * ((p.v : Int) * (p.v : Int))) * num =
          32 * (p.L : Int) ^ 5 * (p.N : Int) *
          (((p.v : Int) * (p.v : Int) * ((p.v : Int) * (p.v : Int))) * num) := by ac_rfl
      omega
    have eL1 : (p.q : Int) * (2 * ((p.v : Int) * (p.v : Int) * ((p.v : Int) + (p.L : Int) ^ 4 * (p.v : Int))) *
        (((p.v + 2 : Nat) : Int) * ((p.v + 2 : Nat) : Int) * ((p.N : Int) - (p.v : Int) * (p.v : Int)) * num)) =
        2 * ((p.v : Int) * (p.v : Int)) * ((p.v : Int) + (p.L : Int) ^ 4 * (p.v : Int)) *
        (((p.v + 2 : Nat) : Int) * ((p.v + 2 : Nat) : Int) * ((p.q : Int) * ((p.N : Int) - (p.v : Int) * (p.v : Int)))) * num := by ac_rfl
    have eR1 : 2 * ((p.v : Int) * (p.v : Int)) * (2 * (p.L : Int) ^ 4 * (p.v : Int)) *
        (4 * ((p.v : Int) * (p.v : Int)) * (2 * (p.L : Int) * (p.v : Int))) * num =
        32 * (p.L : Int) ^ 5 * ((p.v : Int) * (p.v : Int)) *
        ((p.v : Int) * (p.v : Int) * ((p.v : Int) * (p.v : Int))) * num := by
      have hc : 2 * ((p.v : Int) * (p.v : Int)) * (2 * (p.L : Int) ^ 4 * (p.v : Int)) *
          (4 * ((p.v : Int) * (p.v : Int)) * (2 * (p.L : Int) * (p.v : Int))) * num =
          (2 * 2 * 4 * 2) * ((p.L : Int) ^ 4 * (p.L : Int)) * ((p.v : Int) * (p.v : Int)) *
          ((p.v : Int) * (p.v : Int) * ((p.v : Int) * (p.v : Int))) * num := by ac_rfl
      rw [hc, hL5]; rfl
    omega
  -- Term 2 * q ≤ 32 * L^5 * N * v^4 * num
  have hT2 : (p.q : Int) * (2 * (p.N : Int) * (((p.v + 2 : Nat) : Int) * ((p.v + 2 : Nat) : Int)) *
      (((p.v + 2 : Nat) : Int) * ((p.N : Int) - (p.v : Int) * (p.v : Int)) * num)) ≤
      32 * (p.L : Int) ^ 5 * (p.N : Int) * ((p.v : Int) * (p.v : Int) * ((p.v : Int) * (p.v : Int))) * num := by
    have h1 := Int.mul_le_mul hk3 hqE (Int.mul_nonneg (by omega) hEnn)
      (Int.mul_nonneg (by omega) (Int.mul_nonneg (int_sq_nonneg (p.v : Int)) (by omega)))
    have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.mul_nonneg (by omega : (0 : Int) ≤ 2) (by omega : 0 ≤ (p.N : Int)))
    have h3 := Int.mul_le_mul_of_nonneg_right h2 hnum
    have hL15 : (p.L : Int) ≤ (p.L : Int) ^ 5 := by
      have := p.L_pow_mono (m := 1) (n := 5) (by decide)
      have hc : ((p.L ^ 5 : Nat) : Int) = (p.L : Int) ^ 5 := by simp [Nat.pow_succ, Int.pow_succ, int_pow_zero]
      simp only [Nat.pow_one] at this; omega
    have hLstep := Int.mul_le_mul_of_nonneg_left hL15 (by omega : (0 : Int) ≤ 32)
    have hLstep2 := Int.mul_le_mul_of_nonneg_right hLstep
      (Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ (p.N : Int))
        (Int.mul_nonneg (int_sq_nonneg (p.v : Int)) (int_sq_nonneg (p.v : Int)))) hnum)
    have eL2 : (p.q : Int) * (2 * (p.N : Int) * (((p.v + 2 : Nat) : Int) * ((p.v + 2 : Nat) : Int)) *
        (((p.v + 2 : Nat) : Int) * ((p.N : Int) - (p.v : Int) * (p.v : Int)) * num)) =
        2 * (p.N : Int) * (((p.v + 2 : Nat) : Int) * ((p.v + 2 : Nat) : Int) * ((p.v + 2 : Nat) : Int) *
          ((p.q : Int) * ((p.N : Int) - (p.v : Int) * (p.v : Int)))) * num := by ac_rfl
    have eR2 : 2 * (p.N : Int) * (8 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) * (2 * (p.L : Int) * (p.v : Int))) * num =
        32 * (p.L : Int) * ((p.N : Int) * ((p.v : Int) * (p.v : Int) * ((p.v : Int) * (p.v : Int))) * num) := by
      have hc : 2 * (p.N : Int) * (8 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) * (2 * (p.L : Int) * (p.v : Int))) * num =
          (2 * 8 * 2) * (p.L : Int) * ((p.N : Int) * ((p.v : Int) * (p.v : Int) * ((p.v : Int) * (p.v : Int))) * num) := by ac_rfl
      rw [hc]; rfl
    have eR3 : 32 * (p.L : Int) ^ 5 * ((p.N : Int) * ((p.v : Int) * (p.v : Int) * ((p.v : Int) * (p.v : Int))) * num) =
        32 * (p.L : Int) ^ 5 * (p.N : Int) * ((p.v : Int) * (p.v : Int) * ((p.v : Int) * (p.v : Int))) * num := by ac_rfl
    omega
  -- Cancel v^2 > 0
  have htot : ((p.v : Int) * (p.v : Int)) *
      ((p.q : Int) * den * sumInt p.N (fun r => G0_ind p A r * Y_sq_cutoff p A num den r)) ≤
      ((p.v : Int) * (p.v : Int)) *
      (64 * (p.L : Int) ^ 5 * (p.N : Int) * ((p.v : Int) * (p.v : Int)) * num) := by
    rw [Int.mul_add] at hYq
    have eA : (p.v : Int) * (p.v : Int) *
        ((p.q : Int) * den * sumInt p.N (fun r => G0_ind p A r * Y_sq_cutoff p A num den r)) =
        (p.q : Int) * (den * ((p.v : Int) * (p.v : Int)) *
          sumInt p.N (fun r => G0_ind p A r * Y_sq_cutoff p A num den r)) := by ac_rfl
    have eB : (p.v : Int) * (p.v : Int) * (64 * (p.L : Int) ^ 5 * (p.N : Int) * ((p.v : Int) * (p.v : Int)) * num) =
        32 * (p.L : Int) ^ 5 * (p.N : Int) * ((p.v : Int) * (p.v : Int) * ((p.v : Int) * (p.v : Int))) * num +
        32 * (p.L : Int) ^ 5 * (p.N : Int) * ((p.v : Int) * (p.v : Int) * ((p.v : Int) * (p.v : Int))) * num := by
      have hc : (p.v : Int) * (p.v : Int) * (64 * (p.L : Int) ^ 5 * (p.N : Int) * ((p.v : Int) * (p.v : Int)) * num) =
          (32 + 32) * ((p.L : Int) ^ 5 * (p.N : Int) * ((p.v : Int) * (p.v : Int) * ((p.v : Int) * (p.v : Int))) * num) := by ac_rfl
      rw [hc, Int.add_mul]; ac_rfl
    change (p.q : Int) * (den * ((p.v : Int) * (p.v : Int)) *
      sumInt p.N (fun r => G0_ind p A r * Y_sq_cutoff p A num den r)) ≤ _ at hYq
    omega
  exact Int.le_of_mul_le_mul_left htot (Int.mul_pos hvpos hvpos)

/-- Markov retention bound: `10 * |G| ≥ 9 * N`. -/
theorem G_size_ge (p : Params) (A : Fin p.N → Fin (p.v + 2) → Fin p.v) (hcov : IsCoveringArray A) :
    9 * (p.N : Int) ≤ 10 * sumInt p.N (G_ind p A) := by
  -- Count bad rows: N - |G| ≤ bad_h + bad_b + bad_Y1 + bad_Y2 + bad_Y3
  have hL : 1000 ≤ (p.L : Int) := by have := p.hL; omega
  have hqpos : (0 : Int) < p.q := by have := p.q_pos; omega
  have hvpos : (0 : Int) < p.v := by have := p.v_pos; omega
  have _hNpos : (0 : Int) < p.N := by have := p.N_pos; omega
  have _hLq2_pos : 0 < (p.L : Int) ^ 2 * (p.q : Int) ^ 2 :=
    Int.mul_pos (int_pow_pos (by omega) 2) (int_pow_pos hqpos 2)
  have hWpos : 0 < cellDenom A := cellDenom_pos A hcov
  -- Step 1: L * bad_h ≤ 8 * N
  have hbad_h : (p.L : Int) * sumInt p.N (fun r =>
      if (p.L : Int) ^ 2 * (p.q : Int) ^ 2 < h_arr A r then (1 : Int) else 0) ≤ 8 * (p.N : Int) := by
    have hm := markov_int (fun r => h_arr A r) (h_nonneg A hcov) ((p.L : Int) ^ 2 * (p.q : Int) ^ 2)
    have hs := sum_h_le A hcov
    have hk : ((p.v + 2 : Nat) : Int) ≤ 2 * (p.v : Int) := by have := p.k_le_two_v; unfold Params.k at this; omega
    have hvE : (p.v : Int) + ((p.N : Int) - (p.v : Int) * (p.v : Int)) ≤ 2 * (p.v : Int) := by
      have := p.v_add_E_le_two_v; unfold Params.E at this
      have hle := p.hv_le_N
      have _hc : ((p.v * p.v : Nat) : Int) = (p.v : Int) * (p.v : Int) := by simp
      omega
    have hEnn : 0 ≤ (p.N : Int) - (p.v : Int) * (p.v : Int) := by
      have := p.hv_le_N
      have _hc : ((p.v * p.v : Nat) : Int) = (p.v : Int) * (p.v : Int) := by simp
      omega
    have hEub : (p.N : Int) - (p.v : Int) * (p.v : Int) ≤ 2 * (p.L : Int) * (p.q : Int) ^ 2 := by
      have h1 := p.E_le_two_L_q2; unfold Params.E at h1
      have _hle := p.hv_le_N
      have _hc1 : ((p.v * p.v : Nat) : Int) = (p.v : Int) * (p.v : Int) := by simp
      have hc2 : ((2 * p.L * p.q ^ 2 : Nat) : Int) = 2 * (p.L : Int) * (p.q : Int) ^ 2 := by
        simp [Nat.pow_succ, Int.pow_succ, int_pow_zero]
      omega
    have hv2N : (p.v : Int) * (p.v : Int) ≤ (p.N : Int) := by
      have := p.hv_le_N
      have _hc : ((p.v * p.v : Nat) : Int) = (p.v : Int) * (p.v : Int) := by simp
      omega
    have h1 := Int.mul_le_mul hk hvE (by omega) (by omega)
    have h2 := Int.mul_le_mul h1 hEub hEnn (Int.mul_nonneg (by omega) (by omega))
    have h8 : 2 * (p.v : Int) * (2 * (p.v : Int)) * (2 * (p.L : Int) * (p.q : Int) ^ 2) ≤
        8 * (p.N : Int) * ((p.L : Int) * (p.q : Int) ^ 2) := by
      have e1 : 2 * (p.v : Int) * (2 * (p.v : Int)) * (2 * (p.L : Int) * (p.q : Int) ^ 2) =
          8 * ((p.v : Int) * (p.v : Int)) * ((p.L : Int) * (p.q : Int) ^ 2) := by
        have : 2 * (p.v : Int) * (2 * (p.v : Int)) * (2 * (p.L : Int) * (p.q : Int) ^ 2) =
            (2 * 2 * 2) * ((p.v : Int) * (p.v : Int)) * ((p.L : Int) * (p.q : Int) ^ 2) := by ac_rfl
        rw [this]; rfl
      rw [e1]
      have hm1 := Int.mul_le_mul_of_nonneg_left hv2N (by omega : (0 : Int) ≤ 8)
      exact Int.mul_le_mul_of_nonneg_right hm1 (Int.mul_nonneg (by omega) (int_pow_nonneg (by omega) 2))
    have hfac : 0 < (p.L : Int) * (p.q : Int) ^ 2 := Int.mul_pos (by omega) (int_pow_pos hqpos 2)
    have hmul : ((p.L : Int) * (p.q : Int) ^ 2) * ((p.L : Int) * sumInt p.N (fun r =>
        if (p.L : Int) ^ 2 * (p.q : Int) ^ 2 < h_arr A r then (1 : Int) else 0)) ≤
        ((p.L : Int) * (p.q : Int) ^ 2) * (8 * (p.N : Int)) := by
      have eL : ((p.L : Int) * (p.q : Int) ^ 2) * ((p.L : Int) * sumInt p.N (fun r =>
          if (p.L : Int) ^ 2 * (p.q : Int) ^ 2 < h_arr A r then (1 : Int) else 0)) =
          (p.L : Int) ^ 2 * (p.q : Int) ^ 2 * sumInt p.N (fun r =>
            if (p.L : Int) ^ 2 * (p.q : Int) ^ 2 < h_arr A r then (1 : Int) else 0) := by
        have hp : (p.L : Int) ^ 2 = (p.L : Int) * (p.L : Int) := by simp [Int.pow_succ, int_pow_zero]
        rw [hp]; ac_rfl
      have eR : ((p.L : Int) * (p.q : Int) ^ 2) * (8 * (p.N : Int)) =
          8 * (p.N : Int) * ((p.L : Int) * (p.q : Int) ^ 2) := by ac_rfl
      omega
    exact Int.le_of_mul_le_mul_left hmul hfac
  -- Step 2: L * bad_b ≤ 8 * N
  have hbad_b : (p.L : Int) * sumInt p.N (fun r =>
      if cellDenom A * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2) < b_scaled A r then (1 : Int) else 0) ≤
      8 * (p.N : Int) := by
    have hm := markov_int (fun r => b_scaled A r) (b_scaled_nonneg A hcov)
      (cellDenom A * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2))
    rw [sum_b_scaled A] at hm
    have hk : ((p.v + 2 : Nat) : Int) ≤ 2 * (p.v : Int) := by have := p.k_le_two_v; unfold Params.k at this; omega
    have hk1 : ((p.v + 1 : Nat) : Int) ≤ 2 * (p.v : Int) := by omega
    have hEnn : 0 ≤ (p.N : Int) - (p.v : Int) * (p.v : Int) := by
      have := p.hv_le_N
      have _hc : ((p.v * p.v : Nat) : Int) = (p.v : Int) * (p.v : Int) := by simp
      omega
    have hEub : (p.N : Int) - (p.v : Int) * (p.v : Int) ≤ 2 * (p.L : Int) * (p.q : Int) ^ 2 := by
      have h1 := p.E_le_two_L_q2; unfold Params.E at h1
      have _hle := p.hv_le_N
      have _hc1 : ((p.v * p.v : Nat) : Int) = (p.v : Int) * (p.v : Int) := by simp
      have hc2 : ((2 * p.L * p.q ^ 2 : Nat) : Int) = 2 * (p.L : Int) * (p.q : Int) ^ 2 := by
        simp [Nat.pow_succ, Int.pow_succ, int_pow_zero]
      omega
    have hv2N : (p.v : Int) * (p.v : Int) ≤ (p.N : Int) := by
      have := p.hv_le_N
      have _hc : ((p.v * p.v : Nat) : Int) = (p.v : Int) * (p.v : Int) := by simp
      omega
    have h1 := Int.mul_le_mul hk hk1 (by omega) (by omega)
    have h2 := Int.mul_le_mul h1 hEub hEnn (Int.mul_nonneg (by omega) (by omega))
    have h8 : 2 * (p.v : Int) * (2 * (p.v : Int)) * (2 * (p.L : Int) * (p.q : Int) ^ 2) ≤
        8 * (p.N : Int) * ((p.L : Int) * (p.q : Int) ^ 2) := by
      have e1 : 2 * (p.v : Int) * (2 * (p.v : Int)) * (2 * (p.L : Int) * (p.q : Int) ^ 2) =
          8 * ((p.v : Int) * (p.v : Int)) * ((p.L : Int) * (p.q : Int) ^ 2) := by
        have : 2 * (p.v : Int) * (2 * (p.v : Int)) * (2 * (p.L : Int) * (p.q : Int) ^ 2) =
            (2 * 2 * 2) * ((p.v : Int) * (p.v : Int)) * ((p.L : Int) * (p.q : Int) ^ 2) := by ac_rfl
        rw [this]; rfl
      rw [e1]
      exact Int.mul_le_mul_of_nonneg_right
        (Int.mul_le_mul_of_nonneg_left hv2N (by omega : (0 : Int) ≤ 8))
        (Int.mul_nonneg (by omega) (int_pow_nonneg (by omega) 2))
    have hW2 := Int.mul_le_mul_of_nonneg_left (Int.le_trans h2 h8) (by omega : 0 ≤ cellDenom A)
    have hfac : 0 < cellDenom A * ((p.L : Int) * (p.q : Int) ^ 2) :=
      Int.mul_pos hWpos (Int.mul_pos (by omega) (int_pow_pos hqpos 2))
    have hmul : (cellDenom A * ((p.L : Int) * (p.q : Int) ^ 2)) * ((p.L : Int) * sumInt p.N (fun r =>
        if cellDenom A * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2) < b_scaled A r then (1 : Int) else 0)) ≤
        (cellDenom A * ((p.L : Int) * (p.q : Int) ^ 2)) * (8 * (p.N : Int)) := by
      have eL : (cellDenom A * ((p.L : Int) * (p.q : Int) ^ 2)) * ((p.L : Int) * sumInt p.N (fun r =>
          if cellDenom A * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2) < b_scaled A r then (1 : Int) else 0)) =
          cellDenom A * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2) * sumInt p.N (fun r =>
            if cellDenom A * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2) < b_scaled A r then (1 : Int) else 0) := by
        have hp : (p.L : Int) ^ 2 = (p.L : Int) * (p.L : Int) := by simp [Int.pow_succ, int_pow_zero]
        rw [hp]; ac_rfl
      have eR : (cellDenom A * ((p.L : Int) * (p.q : Int) ^ 2)) * (8 * (p.N : Int)) =
          cellDenom A * (8 * (p.N : Int) * ((p.L : Int) * (p.q : Int) ^ 2)) := by ac_rfl
      omega
    exact Int.le_of_mul_le_mul_left hmul hfac
  -- Step 3: Generic Markov for Y cutoffs: L^5 * bad_Y ≤ 64 * N, hence L * bad_Y ≤ N (since 64 ≤ L^4)
  have hbad_Y : ∀ (num den : Int), 0 < num → 0 < den →
      (p.L : Int) * sumInt p.N (fun r =>
        if (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * num <
           (p.q : Int) * den * (G0_ind p A r * Y_sq_cutoff p A num den r) then (1 : Int) else 0) ≤
      (p.N : Int) := by
    intro num den hnum hden
    have hnn : ∀ r, 0 ≤ (p.q : Int) * den * (G0_ind p A r * Y_sq_cutoff p A num den r) := by
      intro r
      apply Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega))
      apply Int.mul_nonneg (by unfold G0_ind; split <;> omega)
      unfold Y_sq_cutoff
      apply sumInt_nonneg; intro c; apply sumInt_nonneg; intro a
      exact Int.mul_nonneg (by split <;> omega) (sq_pos _)
    have hm := markov_int (fun r => (p.q : Int) * den * (G0_ind p A r * Y_sq_cutoff p A num den r))
      hnn ((p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * num)
    rw [sumInt_mul_left] at hm
    have hY := Y_sum_on_G0 p A hcov num den (by omega) hden
    have h64_le_L4 : 64 ≤ (p.L : Int) ^ 4 := by
      have h2 : 1000 * 1000 ≤ (p.L : Int) * (p.L : Int) := Int.mul_le_mul hL hL (by omega) (by omega)
      have h4 : (1000 * 1000) * (1000 * 1000) ≤ ((p.L : Int) * (p.L : Int)) * ((p.L : Int) * (p.L : Int)) :=
        Int.mul_le_mul h2 h2 (by omega) (by omega)
      have hp : (p.L : Int) ^ 4 = ((p.L : Int) * (p.L : Int)) * ((p.L : Int) * (p.L : Int)) := by
        simp [Int.pow_succ, int_pow_zero]; ac_rfl
      omega
    have h64_L6 : 64 * ((p.L : Int) ^ 5 * (p.L : Int)) ≤ (p.L : Int) ^ 10 := by
      have hp10 : (p.L : Int) ^ 10 = (p.L : Int) ^ 4 * ((p.L : Int) ^ 5 * (p.L : Int)) := by
        have h1 := int_pow_add (p.L : Int) 4 6
        have h2 : (p.L : Int) ^ 6 = (p.L : Int) ^ 5 * (p.L : Int) := Int.pow_succ (p.L : Int) 5
        rw [h1, h2]
      rw [hp10]
      exact Int.mul_le_mul_of_nonneg_right h64_le_L4
        (Int.mul_nonneg (int_pow_nonneg (by omega) 5) (by omega))
    have hcnt_nn : 0 ≤ sumInt p.N (fun r =>
        if (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * num <
           (p.q : Int) * den * (G0_ind p A r * Y_sq_cutoff p A num den r) then (1 : Int) else 0) :=
      sumInt_nonneg (fun _ => by split <;> omega)
    have hfac : 0 < 64 * (p.L : Int) ^ 5 * ((p.v : Int) * (p.v : Int)) * num :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (int_pow_pos (by omega) 5))
        (Int.mul_pos hvpos hvpos)) hnum
    have hstep : (64 * (p.L : Int) ^ 5 * ((p.v : Int) * (p.v : Int)) * num) * ((p.L : Int) * sumInt p.N (fun r =>
        if (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * num <
           (p.q : Int) * den * (G0_ind p A r * Y_sq_cutoff p A num den r) then (1 : Int) else 0)) ≤
        (64 * (p.L : Int) ^ 5 * ((p.v : Int) * (p.v : Int)) * num) * (p.N : Int) := by
      have h1 := Int.mul_le_mul_of_nonneg_right h64_L6
        (Int.mul_nonneg (Int.mul_nonneg (int_sq_nonneg (p.v : Int)) (by omega : 0 ≤ num)) hcnt_nn)
      have eL1 : 64 * ((p.L : Int) ^ 5 * (p.L : Int)) * (((p.v : Int) * (p.v : Int)) * num * sumInt p.N (fun r =>
          if (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * num <
             (p.q : Int) * den * (G0_ind p A r * Y_sq_cutoff p A num den r) then (1 : Int) else 0)) =
          (64 * (p.L : Int) ^ 5 * ((p.v : Int) * (p.v : Int)) * num) * ((p.L : Int) * sumInt p.N (fun r =>
            if (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * num <
               (p.q : Int) * den * (G0_ind p A r * Y_sq_cutoff p A num den r) then (1 : Int) else 0)) := by ac_rfl
      have eL2 : (p.L : Int) ^ 10 * (((p.v : Int) * (p.v : Int)) * num * sumInt p.N (fun r =>
          if (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * num <
             (p.q : Int) * den * (G0_ind p A r * Y_sq_cutoff p A num den r) then (1 : Int) else 0)) =
          (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * num * sumInt p.N (fun r =>
            if (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * num <
               (p.q : Int) * den * (G0_ind p A r * Y_sq_cutoff p A num den r) then (1 : Int) else 0) := by ac_rfl
      have eR : (64 * (p.L : Int) ^ 5 * ((p.v : Int) * (p.v : Int)) * num) * (p.N : Int) =
          64 * (p.L : Int) ^ 5 * (p.N : Int) * ((p.v : Int) * (p.v : Int)) * num := by ac_rfl
      omega
    exact Int.le_of_mul_le_mul_left hstep hfac
  -- Instantiate for the 3 cutoffs
  have hY1 := hbad_Y (p.q : Int) ((p.L : Int) ^ 2200) hqpos (int_pow_pos (by omega) 2200)
  have hY2 := hbad_Y ((p.L : Int) ^ 22 * (p.q : Int)) 1 (Int.mul_pos (int_pow_pos (by omega) 22) hqpos) (by omega)
  have hY3 := hbad_Y ((p.L : Int) ^ 80 * (p.q : Int)) 1 (Int.mul_pos (int_pow_pos (by omega) 80) hqpos) (by omega)
  -- Pointwise: 1 - G_ind r ≤ sum of the 5 bad indicators
  have hpt : ∀ r : Fin p.N, 1 - G_ind p A r ≤
      (if (p.L : Int) ^ 2 * (p.q : Int) ^ 2 < h_arr A r then 1 else 0) +
      (if cellDenom A * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2) < b_scaled A r then 1 else 0) +
      (if (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * (p.q : Int) <
          (p.q : Int) * (p.L : Int) ^ 2200 * (G0_ind p A r * Y_sq_cutoff p A (p.q : Int) ((p.L : Int) ^ 2200) r) then 1 else 0) +
      (if (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * ((p.L : Int) ^ 22 * (p.q : Int)) <
          (p.q : Int) * 1 * (G0_ind p A r * Y_sq_cutoff p A ((p.L : Int) ^ 22 * (p.q : Int)) 1 r) then 1 else 0) +
      (if (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * ((p.L : Int) ^ 80 * (p.q : Int)) <
          (p.q : Int) * 1 * (G0_ind p A r * Y_sq_cutoff p A ((p.L : Int) ^ 80 * (p.q : Int)) 1 r) then 1 else 0) := by
    intro r
    have hnn5 : ∀ (a b c d e : Int), 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e → 0 ≤ a + b + c + d + e := by omega
    by_cases hG : inG p A r
    · have h1 : G_ind p A r = 1 := if_pos hG
      rw [h1, Int.sub_self]
      exact hnn5 _ _ _ _ _ (by split <;> omega) (by split <;> omega) (by split <;> omega) (by split <;> omega) (by split <;> omega)
    · have h0 : G_ind p A r = 0 := if_neg hG
      rw [h0, Int.sub_zero]
      by_cases hg0 : inG0 p A r
      · have hG0_1 : G0_ind p A r = 1 := if_pos hg0
        rw [hG0_1, Int.one_mul, Int.one_mul, Int.one_mul]
        -- One of the 3 Y bounds must fail.
        unfold inG at hG
        by_cases hy1 : (p.L : Int) ^ 2200 * Y_sq_cutoff p A (p.q : Int) ((p.L : Int) ^ 2200) r ≤
            (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int))
        · by_cases hy2 : Y_sq_cutoff p A ((p.L : Int) ^ 22 * (p.q : Int)) 1 r ≤
              (p.L : Int) ^ 32 * ((p.v : Int) * (p.v : Int))
          · -- hy3 must fail
            have hy3 : (p.L : Int) ^ 90 * ((p.v : Int) * (p.v : Int)) <
                Y_sq_cutoff p A ((p.L : Int) ^ 80 * (p.q : Int)) 1 r := by
              by_cases h : Y_sq_cutoff p A ((p.L : Int) ^ 80 * (p.q : Int)) 1 r ≤
                  (p.L : Int) ^ 90 * ((p.v : Int) * (p.v : Int))
              · exact False.elim (hG ⟨hg0, hy1, hy2, h⟩)
              · omega
            have hmul := Int.mul_lt_mul_of_pos_left hy3 hqpos
            have hp90 : (p.L : Int) ^ 10 * (p.L : Int) ^ 80 = (p.L : Int) ^ 90 := (int_pow_add (p.L : Int) 10 80).symm
            have hcond : (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * ((p.L : Int) ^ 80 * (p.q : Int)) <
                (p.q : Int) * 1 * Y_sq_cutoff p A ((p.L : Int) ^ 80 * (p.q : Int)) 1 r := by
              have eL : (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * ((p.L : Int) ^ 80 * (p.q : Int)) =
                  (p.q : Int) * ((p.L : Int) ^ 90 * ((p.v : Int) * (p.v : Int))) := by
                rw [← hp90,
                    Int.mul_comm ((p.L : Int) ^ 80) (p.q : Int),
                    ← Int.mul_assoc, Int.mul_comm _ (p.q : Int),
                    Int.mul_assoc, Int.mul_assoc, Int.mul_comm ((p.v : Int) * (p.v : Int)) ((p.L : Int) ^ 80),
                    ← Int.mul_assoc ((p.L : Int) ^ 10)]
              rw [eL, Int.mul_one]; exact hmul
            rw [if_pos hcond]
            have := hnn5 (if (p.L : Int) ^ 2 * (p.q : Int) ^ 2 < h_arr A r then 1 else 0)
              (if cellDenom A * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2) < b_scaled A r then 1 else 0)
              (if (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * (p.q : Int) <
                  (p.q : Int) * (p.L : Int) ^ 2200 * Y_sq_cutoff p A (p.q : Int) ((p.L : Int) ^ 2200) r then 1 else 0)
              (if (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * ((p.L : Int) ^ 22 * (p.q : Int)) <
                  (p.q : Int) * 1 * Y_sq_cutoff p A ((p.L : Int) ^ 22 * (p.q : Int)) 1 r then 1 else 0) 0
              (by split <;> omega) (by split <;> omega) (by split <;> omega) (by split <;> omega) (by omega)
            omega
          · have hy2' : (p.L : Int) ^ 32 * ((p.v : Int) * (p.v : Int)) <
                Y_sq_cutoff p A ((p.L : Int) ^ 22 * (p.q : Int)) 1 r := by omega
            have hmul := Int.mul_lt_mul_of_pos_left hy2' hqpos
            have hp32 : (p.L : Int) ^ 10 * (p.L : Int) ^ 22 = (p.L : Int) ^ 32 := (int_pow_add (p.L : Int) 10 22).symm
            have hcond : (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * ((p.L : Int) ^ 22 * (p.q : Int)) <
                (p.q : Int) * 1 * Y_sq_cutoff p A ((p.L : Int) ^ 22 * (p.q : Int)) 1 r := by
              have eL : (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * ((p.L : Int) ^ 22 * (p.q : Int)) =
                  (p.q : Int) * ((p.L : Int) ^ 32 * ((p.v : Int) * (p.v : Int))) := by
                rw [← hp32,
                    Int.mul_comm ((p.L : Int) ^ 22) (p.q : Int),
                    ← Int.mul_assoc, Int.mul_comm _ (p.q : Int),
                    Int.mul_assoc, Int.mul_assoc, Int.mul_comm ((p.v : Int) * (p.v : Int)) ((p.L : Int) ^ 22),
                    ← Int.mul_assoc ((p.L : Int) ^ 10)]
              rw [eL, Int.mul_one]; exact hmul
            rw [if_pos hcond]
            have := hnn5 (if (p.L : Int) ^ 2 * (p.q : Int) ^ 2 < h_arr A r then 1 else 0)
              (if cellDenom A * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2) < b_scaled A r then 1 else 0)
              (if (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * (p.q : Int) <
                  (p.q : Int) * (p.L : Int) ^ 2200 * Y_sq_cutoff p A (p.q : Int) ((p.L : Int) ^ 2200) r then 1 else 0)
              0
              (if (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * ((p.L : Int) ^ 80 * (p.q : Int)) <
                  (p.q : Int) * 1 * Y_sq_cutoff p A ((p.L : Int) ^ 80 * (p.q : Int)) 1 r then 1 else 0)
              (by split <;> omega) (by split <;> omega) (by split <;> omega) (by omega) (by split <;> omega)
            omega
        · have hy1' : (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) <
              (p.L : Int) ^ 2200 * Y_sq_cutoff p A (p.q : Int) ((p.L : Int) ^ 2200) r := by omega
          have hmul := Int.mul_lt_mul_of_pos_left hy1' hqpos
          have hcond : (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * (p.q : Int) <
              (p.q : Int) * (p.L : Int) ^ 2200 * Y_sq_cutoff p A (p.q : Int) ((p.L : Int) ^ 2200) r := by
            rw [Int.mul_comm ((p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int))) (p.q : Int),
                Int.mul_assoc (p.q : Int)]
            exact hmul
          rw [if_pos hcond]
          have := hnn5 (if (p.L : Int) ^ 2 * (p.q : Int) ^ 2 < h_arr A r then 1 else 0)
            (if cellDenom A * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2) < b_scaled A r then 1 else 0)
            0
            (if (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * ((p.L : Int) ^ 22 * (p.q : Int)) <
                (p.q : Int) * 1 * Y_sq_cutoff p A ((p.L : Int) ^ 22 * (p.q : Int)) 1 r then 1 else 0)
            (if (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * ((p.L : Int) ^ 80 * (p.q : Int)) <
                (p.q : Int) * 1 * Y_sq_cutoff p A ((p.L : Int) ^ 80 * (p.q : Int)) 1 r then 1 else 0)
            (by split <;> omega) (by split <;> omega) (by omega) (by split <;> omega) (by split <;> omega)
          omega
      · -- inG0 fails: either h > L^2 q^2 or b_scaled > W L^2 q^2
        unfold inG0 at hg0
        by_cases hh : h_arr A r ≤ (p.L : Int) ^ 2 * (p.q : Int) ^ 2
        · have hb : cellDenom A * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2) < b_scaled A r := by
            by_cases hb' : b_scaled A r ≤ cellDenom A * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2)
            · exact False.elim (hg0 ⟨hh, hb'⟩)
            · omega
          rw [if_pos hb]
          have := hnn5 (if (p.L : Int) ^ 2 * (p.q : Int) ^ 2 < h_arr A r then 1 else 0) 0
            (if (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * (p.q : Int) <
                (p.q : Int) * (p.L : Int) ^ 2200 * (G0_ind p A r * Y_sq_cutoff p A (p.q : Int) ((p.L : Int) ^ 2200) r) then 1 else 0)
            (if (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * ((p.L : Int) ^ 22 * (p.q : Int)) <
                (p.q : Int) * 1 * (G0_ind p A r * Y_sq_cutoff p A ((p.L : Int) ^ 22 * (p.q : Int)) 1 r) then 1 else 0)
            (if (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * ((p.L : Int) ^ 80 * (p.q : Int)) <
                (p.q : Int) * 1 * (G0_ind p A r * Y_sq_cutoff p A ((p.L : Int) ^ 80 * (p.q : Int)) 1 r) then 1 else 0)
            (by split <;> omega) (by omega) (by split <;> omega) (by split <;> omega) (by split <;> omega)
          omega
        · have hh' : (p.L : Int) ^ 2 * (p.q : Int) ^ 2 < h_arr A r := by omega
          rw [if_pos hh']
          have := hnn5 0 (if cellDenom A * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2) < b_scaled A r then 1 else 0)
            (if (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * (p.q : Int) <
                (p.q : Int) * (p.L : Int) ^ 2200 * (G0_ind p A r * Y_sq_cutoff p A (p.q : Int) ((p.L : Int) ^ 2200) r) then 1 else 0)
            (if (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * ((p.L : Int) ^ 22 * (p.q : Int)) <
                (p.q : Int) * 1 * (G0_ind p A r * Y_sq_cutoff p A ((p.L : Int) ^ 22 * (p.q : Int)) 1 r) then 1 else 0)
            (if (p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int)) * ((p.L : Int) ^ 80 * (p.q : Int)) <
                (p.q : Int) * 1 * (G0_ind p A r * Y_sq_cutoff p A ((p.L : Int) ^ 80 * (p.q : Int)) 1 r) then 1 else 0)
            (by omega) (by split <;> omega) (by split <;> omega) (by split <;> omega) (by split <;> omega)
          omega
  -- Sum over r and multiply by L ≥ 1000: L * (N - |G|) ≤ (8 + 8 + 1 + 1 + 1) N = 19 N
  have hsum := sumInt_mono hpt
  simp only [sumInt_sub, sumInt_const, sumInt_add] at hsum
  rw [Int.mul_one (p.N : Int)] at hsum
  have hmulL := Int.mul_le_mul_of_nonneg_left hsum (by omega : 0 ≤ (p.L : Int))
  simp only [Int.mul_add] at hmulL
  change (p.L : Int) * ((p.N : Int) - sumInt p.N (G_ind p A)) ≤ _ at hmulL
  have hLbad : (p.L : Int) * ((p.N : Int) - sumInt p.N (G_ind p A)) ≤ 19 * (p.N : Int) := by omega
  have hbad_nn : 0 ≤ (p.N : Int) - sumInt p.N (G_ind p A) := by
    have hle : sumInt p.N (G_ind p A) ≤ (p.N : Int) := by
      have h1 : sumInt p.N (G_ind p A) ≤ sumInt p.N (fun _ => (1 : Int)) :=
        sumInt_mono (fun r => by unfold G_ind; split <;> omega)
      rw [sumInt_const, Int.mul_one] at h1; exact h1
    omega
  have h1000 := Int.mul_le_mul_of_nonneg_right hL hbad_nn
  omega

/-- Non-light block predicate: `q < L^2200 * exc A c a`. -/
def isNonLight (c : Fin (p.v + 2)) (a : Fin p.v) : Prop :=
  (p.q : Int) < (p.L : Int) ^ 2200 * exc A c a

instance (c : Fin (p.v + 2)) (a : Fin p.v) : Decidable (isNonLight p A c a) :=
  inferInstanceAs (Decidable (_ < _))

def nonLightInd (c : Fin (p.v + 2)) (a : Fin p.v) : Int :=
  if isNonLight p A c a then 1 else 0

/-- On `G`, the number of non-light blocks in row `r` is at most `M = L^2202 * q`. -/
theorem nonLight_deg_le_M (r : Fin p.N) (hr : inG p A r) :
    sumInt (p.v + 2) (fun c => nonLightInd p A c (A r c)) ≤ (p.M : Int) := by
  have hqpos : (0 : Int) < p.q := by have := p.q_pos; omega
  have hLpos : (0 : Int) < p.L := by have := p.L_pos; omega
  have hpt : ∀ c : Fin (p.v + 2),
      (p.q : Int) * nonLightInd p A c (A r c) ≤ (p.L : Int) ^ 2200 * exc A c (A r c) := by
    intro c
    unfold nonLightInd isNonLight
    by_cases h : (p.q : Int) < (p.L : Int) ^ 2200 * exc A c (A r c)
    · rw [if_pos h, Int.mul_one]; omega
    · rw [if_neg h, Int.mul_zero]
      exact Int.mul_nonneg (int_pow_nonneg (by omega) 2200) (exc_nonneg A hcov c (A r c))
  have hsum := sumInt_mono hpt
  rw [sumInt_mul_left, sumInt_mul_left] at hsum
  have hh := hr.1.1
  have hm := Int.mul_le_mul_of_nonneg_left hh (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 2200)
  have hM : (p.q : Int) * (p.M : Int) = (p.L : Int) ^ 2200 * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2) := by
    unfold Params.M
    have hpow : ((p.L ^ 2202 : Nat) : Int) = (p.L : Int) ^ 2202 := by
      have hg : ∀ m : Nat, ((p.L ^ m : Nat) : Int) = (p.L : Int) ^ m := by
        intro m; induction m with
        | zero => rfl
        | succ m ih => rw [Nat.pow_succ, Int.pow_succ, Int.ofNat_mul, ih]
      exact hg 2202
    have hadd : (p.L : Int) ^ 2200 * (p.L : Int) ^ 2 = (p.L : Int) ^ 2202 :=
      (int_pow_add (p.L : Int) 2200 2).symm
    have hq2 : (p.q : Int) ^ 2 = (p.q : Int) * (p.q : Int) := by simp [Int.pow_succ, int_pow_zero]
    rw [Int.ofNat_mul, hpow, ← hadd, hq2,
        Int.mul_comm (p.q : Int), Int.mul_assoc ((p.L : Int) ^ 2200),
        Int.mul_assoc ((p.L : Int) ^ 2200), Int.mul_assoc ((p.L : Int) ^ 2)]
  have hmul : (p.q : Int) * sumInt (p.v + 2) (fun c => nonLightInd p A c (A r c)) ≤
      (p.q : Int) * (p.M : Int) := by
    change (p.q : Int) * _ ≤ (p.L : Int) ^ 2200 * h_arr A r at hsum
    omega
  exact Int.le_of_mul_le_mul_left hmul hqpos

/-- Light-block ordered-pair bound on `G` (Eq. 4 precursor, pure integers):
    `L^2200 * ∑_{s ≠ r} (m_{rs} - j_{rs}) * (m_{rs} - 1) ≤ 2 * L^2 * q^3`. -/
theorem light_pair_bound_on_G (r : Fin p.N) (hr : inG p A r) :
    let j_row : Fin p.N → Int := fun s =>
      sumInt (p.v + 2) (fun c => nonLightInd p A c (A r c) * ind (A r c = A s c))
    (p.L : Int) ^ 2200 * sumInt p.N (fun s =>
      if s = r then 0 else (m_arr A r s - j_row s) * (m_arr A r s - 1)) ≤
    2 * (p.L : Int) ^ 2 * (p.q : Int) ^ 3 := by
  intro j_row
  -- First prove exact identity: ∑_{s ≠ r} (m - j)(m - 1) = ∑_{c1 light, c2 ≠ c1} (cell - 1)
  have hident : sumInt p.N (fun s => if s = r then 0 else (m_arr A r s - j_row s) * (m_arr A r s - 1)) =
      sumInt (p.v + 2) (fun c1 => sumInt (p.v + 2) (fun c2 =>
        if c1 = c2 then 0 else (1 - nonLightInd p A c1 (A r c1)) * (cell A c1 (A r c1) c2 (A r c2) - 1))) := by
    have hdiff : ∀ s, m_arr A r s - j_row s =
        sumInt (p.v + 2) (fun c1 => (1 - nonLightInd p A c1 (A r c1)) * ind (A r c1 = A s c1)) := by
      intro s
      unfold m_arr
      change sumInt (p.v + 2) (fun c => ind (A r c = A s c)) -
        sumInt (p.v + 2) (fun c => nonLightInd p A c (A r c) * ind (A r c = A s c)) = _
      rw [← sumInt_sub]
      apply sumInt_congr; intro c
      rw [Int.sub_mul, Int.one_mul]
    have hprod : ∀ s, (m_arr A r s - j_row s) * (m_arr A r s - 1) =
        sumInt (p.v + 2) (fun c1 => sumInt (p.v + 2) (fun c2 =>
          if c1 = c2 then 0 else
            (1 - nonLightInd p A c1 (A r c1)) * (ind (A r c1 = A s c1) * ind (A r c2 = A s c2)))) := by
      intro s
      rw [hdiff s]
      have hm_eq : ∀ c1, (1 - nonLightInd p A c1 (A r c1)) * ind (A r c1 = A s c1) * (m_arr A r s - 1) =
          sumInt (p.v + 2) (fun c2 => if c1 = c2 then 0 else
            (1 - nonLightInd p A c1 (A r c1)) * (ind (A r c1 = A s c1) * ind (A r c2 = A s c2))) := by
        intro c1
        by_cases h1 : A r c1 = A s c1
        · have hi1 : ind (A r c1 = A s c1) = 1 := by unfold ind; simp [h1]
          rw [hi1, Int.mul_one]
          have hm1 : m_arr A r s - 1 = sumInt (p.v + 2) (fun c2 => if c1 = c2 then 0 else ind (A r c2 = A s c2)) := by
            unfold m_arr
            have hs : ∀ c2, ind (A r c2 = A s c2) =
                (if c1 = c2 then ind (A r c2 = A s c2) else 0) + (if c1 = c2 then 0 else ind (A r c2 = A s c2)) := by
              intro c2; by_cases hc : c1 = c2 <;> simp [hc]
            rw [sumInt_congr hs, sumInt_add, sumInt_delta_sym c1 (fun c2 => ind (A r c2 = A s c2)), hi1]
            omega
          rw [hm1, ← sumInt_mul_left]
          apply sumInt_congr; intro c2
          by_cases hc : c1 = c2 <;> simp [hc]
        · have hi0 : ind (A r c1 = A s c1) = 0 := by unfold ind; simp [h1]
          rw [hi0, Int.mul_zero, Int.zero_mul]
          exact Eq.symm (sumInt_eq_zero (fun c2 => by by_cases hc : c1 = c2 <;> simp [hc]))
      rw [← sumInt_mul_right]
      exact sumInt_congr hm_eq
    have hstep : ∀ s, (if s = r then (0 : Int) else (m_arr A r s - j_row s) * (m_arr A r s - 1)) =
        sumInt (p.v + 2) (fun c1 => sumInt (p.v + 2) (fun c2 =>
          if c1 = c2 then 0 else
            (if s = r then 0 else (1 - nonLightInd p A c1 (A r c1)) * (ind (A r c1 = A s c1) * ind (A r c2 = A s c2))))) := by
      intro s
      by_cases hsr : s = r
      · simp [hsr, sumInt_zero]
      · simp only [hsr, ↓reduceIte, hprod s]
    rw [sumInt_congr hstep, sumInt_swap]
    apply sumInt_congr; intro c1
    rw [sumInt_swap]
    apply sumInt_congr; intro c2
    by_cases hc : c1 = c2
    · simp [hc, sumInt_zero]
    · simp only [hc, ↓reduceIte]
      have hfac : ∀ s, (if s = r then (0 : Int) else
            (1 - nonLightInd p A c1 (A r c1)) * (ind (A r c1 = A s c1) * ind (A r c2 = A s c2))) =
          (1 - nonLightInd p A c1 (A r c1)) *
            (B_arr A s c1 (A r c1) * B_arr A s c2 (A r c2) - (if s = r then 1 else 0)) := by
        intro s
        unfold B_arr ind
        by_cases hsr : s = r
        · subst hsr; simp
        · rw [if_neg hsr, if_neg hsr, Int.sub_zero]
          congr 1
          by_cases h1 : A r c1 = A s c1 <;> by_cases h2 : A r c2 = A s c2
          · simp [h1, h2]
          · have h2' : A s c2 ≠ A r c2 := fun h => h2 h.symm; simp [h1, h2, h2']
          · have h1' : A s c1 ≠ A r c1 := fun h => h1 h.symm; simp [h1, h1', h2]
          · have h1' : A s c1 ≠ A r c1 := fun h => h1 h.symm
            have h2' : A s c2 ≠ A r c2 := fun h => h2 h.symm
            simp [h1, h1', h2, h2']
      rw [sumInt_congr hfac, sumInt_mul_left, sumInt_sub, sumInt_delta r (fun _ => 1)]
      rfl
  rw [hident]
  -- Multiply by W = cellDenom A > 0 and bound termwise by (L^2200 + q) * b_scaled
  have hWpos : 0 < cellDenom A := cellDenom_pos A hcov
  have hLpos : (0 : Int) < p.L := by have := p.L_pos; omega
  have hqpos : (0 : Int) < p.q := by have := p.q_pos; omega
  have hL2200_le_q : (p.L : Int) ^ 2200 ≤ (p.q : Int) := by
    have h1 := Nat.le_trans (p.L_pow_mono (m := 2200) (n := 100000) (by decide)) p.L100000_le_q
    have hc : ∀ m : Nat, ((p.L ^ m : Nat) : Int) = (p.L : Int) ^ m := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [Nat.pow_succ, Int.pow_succ]; simp [ih]
    have := hc 2200; omega
  have hpt : ∀ c1 c2 : Fin (p.v + 2),
      cellDenom A * ((p.L : Int) ^ 2200 *
        (if c1 = c2 then 0 else (1 - nonLightInd p A c1 (A r c1)) * (cell A c1 (A r c1) c2 (A r c2) - 1))) ≤
      (2 * (p.q : Int)) *
        (if c1 = c2 then 0 else
          (cellDenom A / cell A c1 (A r c1) c2 (A r c2)) * (cell A c1 (A r c1) c2 (A r c2) - 1)) := by
    intro c1 c2
    by_cases hc : c1 = c2
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      have hc_ge := cell_ge_one A hcov c1 c2 hc (A r c1) (A r c2)
      have hdvd := cell_dvd_cellDenom A c1 c2 hc (A r c1) (A r c2)
      have hcancel : cell A c1 (A r c1) c2 (A r c2) * (cellDenom A / cell A c1 (A r c1) c2 (A r c2)) = cellDenom A :=
        Int.mul_ediv_cancel' hdvd
      have hw_nn : 0 ≤ (cellDenom A / cell A c1 (A r c1) c2 (A r c2)) * (cell A c1 (A r c1) c2 (A r c2) - 1) :=
        Int.mul_nonneg (Int.ediv_nonneg (by omega) (by omega)) (by omega)
      by_cases hnl : isNonLight p A c1 (A r c1)
      · have h1 : nonLightInd p A c1 (A r c1) = 1 := if_pos hnl
        rw [h1, Int.sub_self, Int.zero_mul, Int.mul_zero, Int.mul_zero]
        exact Int.mul_nonneg (by omega) hw_nn
      · have h0 : nonLightInd p A c1 (A r c1) = 0 := if_neg hnl
        rw [h0, Int.sub_zero, Int.one_mul]
        have hlight : (p.L : Int) ^ 2200 * exc A c1 (A r c1) ≤ (p.q : Int) := by
          unfold isNonLight at hnl; omega
        have hd_le := d_le_exc_left A hcov c1 c2 hc (A r c1) (A r c2)
        have hcell_le : (p.L : Int) ^ 2200 * cell A c1 (A r c1) c2 (A r c2) ≤ 2 * (p.q : Int) := by
          have hm := Int.mul_le_mul_of_nonneg_left hd_le (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 2200)
          rw [Int.mul_sub, Int.mul_one] at hm
          omega
        have hm := Int.mul_le_mul_of_nonneg_right hcell_le hw_nn
        have eL : (p.L : Int) ^ 2200 * cell A c1 (A r c1) c2 (A r c2) *
            ((cellDenom A / cell A c1 (A r c1) c2 (A r c2)) * (cell A c1 (A r c1) c2 (A r c2) - 1)) =
            cellDenom A * ((p.L : Int) ^ 2200 * (cell A c1 (A r c1) c2 (A r c2) - 1)) := by
          generalize (p.L : Int) ^ 2200 = L22
          calc L22 * cell A c1 (A r c1) c2 (A r c2) *
              ((cellDenom A / cell A c1 (A r c1) c2 (A r c2)) * (cell A c1 (A r c1) c2 (A r c2) - 1))
              = (cell A c1 (A r c1) c2 (A r c2) * (cellDenom A / cell A c1 (A r c1) c2 (A r c2))) *
                (L22 * (cell A c1 (A r c1) c2 (A r c2) - 1)) := by ac_rfl
            _ = cellDenom A * (L22 * (cell A c1 (A r c1) c2 (A r c2) - 1)) := by rw [hcancel]
        omega
  have hsum := sumInt_mono (fun c1 => sumInt_mono (fun c2 => hpt c1 c2))
  simp only [sumInt_mul_left] at hsum
  have hb := hr.1.2
  have hm := Int.mul_le_mul_of_nonneg_left hb (by omega : 0 ≤ 2 * (p.q : Int))
  have hmul : cellDenom A * ((p.L : Int) ^ 2200 * sumInt (p.v + 2) (fun c1 => sumInt (p.v + 2) (fun c2 =>
      if c1 = c2 then 0 else (1 - nonLightInd p A c1 (A r c1)) * (cell A c1 (A r c1) c2 (A r c2) - 1)))) ≤
      cellDenom A * (2 * (p.L : Int) ^ 2 * (p.q : Int) ^ 3) := by
    have eR : 2 * (p.q : Int) * (cellDenom A * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2)) =
        cellDenom A * (2 * (p.L : Int) ^ 2 * (p.q : Int) ^ 3) := by
      have hp : (p.q : Int) ^ 3 = (p.q : Int) ^ 2 * (p.q : Int) := Int.pow_succ (p.q : Int) 2
      rw [hp]; ac_rfl
    change cellDenom A * _ ≤ 2 * (p.q : Int) * b_scaled A r at hsum
    omega
  exact Int.le_of_mul_le_mul_left hmul hWpos

end TypicalRows

end DivLean
