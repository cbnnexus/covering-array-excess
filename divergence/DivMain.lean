import DivPartition

/-!
Core Lean 4.9.0 end-to-end formalization of Proof.md — Module 4: DivMain.
Section 3 (comparing the two Gram matrices → Eq. 7),
Section 4 (signed sums Eq. 12, triangle re-indexing, Cauchy closure, PSD cut),
and the complete end-to-end theorem `covering_array_divergence`:
  For every integer `L ≥ 1000`, `v` with `2 ^ (L ^ 499) ≤ v`, and strength-two
  covering array `A : Fin N → Fin (v + 2) → Fin v` (arbitrary symbol frequencies,
  coincident indexed rows allowed),
    `L ^ 3 * v ^ 2 < (N - v ^ 2) ^ 3`,
  which implies `N - v^2 > L_real * v^(2/3)` for all real `L_real ≥ 1000` with
  `log_2(v) ≥ L_real^500` (taking `L = ceil(L_real)`).
-/
namespace DivLean
open DivCounting DivAveraging DivClasses
set_option maxHeartbeats 3000000

/-! ## General Helper: Constructive Subset Enumeration & Square Cancellation -/

theorem le_of_sq_le_sq {x y : Int} (hy : 0 ≤ y) (h : sq x ≤ sq y) : x ≤ y ∧ -x ≤ y := by
  constructor
  · by_cases hgt : y < x
    · exfalso
      have h1 := Int.mul_lt_mul_of_pos_right hgt (by omega : 0 < x)
      have h2 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hgt) hy
      unfold sq at h; omega
    · omega
  · by_cases hgt : y < -x
    · exfalso
      have h1 := Int.mul_lt_mul_of_pos_right hgt (by omega : 0 < -x)
      have h2 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hgt) hy
      have hneg : (-x) * (-x) = sq x := Int.neg_mul_neg x x
      unfold sq at h hneg; omega
    · omega

theorem exists_mem_or_none {t : Nat} {α : Type} [DecidableEq α] (f : Fin t → α) (x : α) :
    (∃ i : Fin t, f i = x) ∨ (∀ i : Fin t, f i ≠ x) := by
  induction t with
  | zero => exact Or.inr (fun i => Fin.elim0 i)
  | succ t' ih =>
    by_cases hl : f (Fin.last t') = x
    · exact Or.inl ⟨Fin.last t', hl⟩
    · rcases ih (fun i => f i.castSucc) with ⟨i0, hi0⟩ | hnone
      · exact Or.inl ⟨i0.castSucc, hi0⟩
      · exact Or.inr (fun i => by cases i using Fin.lastCases with | last => exact hl | cast j => exact hnone j)

/-- Constructive enumeration of any decidable subset `P : Fin N → Prop` as an
    injective map `idx : Fin t → Fin N` preserving all `sumInt` aggregations. -/
theorem exists_subset_idx {N : Nat} (P : Fin N → Prop) [DecidablePred P] :
    ∃ (t : Nat) (idx : Fin t → Fin N),
      (∀ i j, idx i = idx j → i = j) ∧
      (∀ i, P (idx i)) ∧
      (∀ r, P r → ∃ i, idx i = r) ∧
      (∀ f : Fin N → Int, sumInt t (fun i => f (idx i)) = sumInt N (fun r => if P r then f r else 0)) := by
  induction N with
  | zero =>
    exact ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun r => Fin.elim0 r, fun _ => rfl⟩
  | succ N ih =>
    rcases ih (fun r => P r.castSucc) with ⟨t, idx, hinj, hmem, hsurj, hsum⟩
    by_cases hlast : P (Fin.last N)
    · refine ⟨t + 1, fun i => Fin.lastCases (Fin.last N) (fun j => (idx j).castSucc) i, ?_, ?_, ?_, ?_⟩
      · intro i j heq
        cases i using Fin.lastCases with
        | last =>
          cases j using Fin.lastCases with
          | last => rfl
          | cast j' =>
            simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at heq
            have hv := congrArg Fin.val heq
            have _hlt := (idx j').isLt
            simp [Fin.last, Fin.castSucc] at hv; omega
        | cast i' =>
          cases j using Fin.lastCases with
          | last =>
            simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at heq
            have hv := congrArg Fin.val heq
            have _hlt := (idx i').isLt
            simp [Fin.last, Fin.castSucc] at hv; omega
          | cast j' =>
            simp only [Fin.lastCases_castSucc] at heq
            exact congrArg Fin.castSucc (hinj i' j' (Fin.castSucc_inj.mp heq))
      · intro i
        cases i using Fin.lastCases with
        | last => simpa using hlast
        | cast j => simpa using hmem j
      · intro r hr
        cases r using Fin.lastCases with
        | last => exact ⟨Fin.last t, by simp⟩
        | cast r' =>
          rcases hsurj r' hr with ⟨i0, hi0⟩
          exact ⟨i0.castSucc, by simp [hi0]⟩
      · intro f
        simp only [sumInt, Fin.lastCases_last, Fin.lastCases_castSucc, if_pos hlast]
        rw [hsum (fun r => f r.castSucc)]
    · refine ⟨t, fun i => (idx i).castSucc, ?_, ?_, ?_, ?_⟩
      · intro i j heq; exact hinj i j (Fin.castSucc_inj.mp heq)
      · intro i; exact hmem i
      · intro r hr
        cases r using Fin.lastCases with
        | last => exact False.elim (hlast hr)
        | cast r' =>
          rcases hsurj r' hr with ⟨i0, hi0⟩
          exact ⟨i0, congrArg Fin.castSucc hi0⟩
      · intro f
        simp only [sumInt, if_neg hlast, Int.add_zero]
        exact hsum (fun r => f r.castSucc)

/-! ## Section 3: Comparing the Two Gram Matrices (Eq. 7, 8, 9, 10, 11) -/

section Section3
variable (p : Params) (A : Fin p.N → Fin (p.v + 2) → Fin p.v) (hcov : IsCoveringArray A)
variable {t : Nat} (ht_ub : (t : Int) ≤ (p.L : Int) ^ 4 * (p.v : Int))
variable (idx : Fin t → Fin p.N) (hinj : ∀ i j, idx i = idx j → i = j)
variable (hT : ∀ i, inG p A (idx i))

def d_blk (bIdx : Fin ((p.v + 2) * p.v)) : Int :=
  d_inc (A_nonlight p A idx) bIdx

def isLeftBlk (bIdx : Fin ((p.v + 2) * p.v)) : Prop :=
  d_blk p A idx bIdx < (p.Dstar : Int)

instance (bIdx : Fin ((p.v + 2) * p.v)) : Decidable (isLeftBlk p A idx bIdx) :=
  inferInstanceAs (Decidable (_ < _))

def F_mat : Rect t ((p.v + 2) * p.v) :=
  fun i bIdx => if isLeftBlk p A idx bIdx then A_nonlight p A idx i bIdx else 0

def J_prime : Mat t := mixed (F_mat p A idx) (F_mat p A idx)
def C_mat : Mat t := fun i j => if 0 < P_sub p A idx i j then J_prime p A idx i j else 0
def B_prime : Mat t := fun i j => J_prime p A idx i j - C_mat p A idx i j

/-- Total sum of `j_TT` is at most `3 * L^8 * v^2` (via Cauchy + `j_TT_energy_le`). -/
theorem total_jTT_le :
    total (mixed (A_nonlight p A idx) (A_nonlight p A idx)) ≤
      3 * (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) := by
  let M := mixed (A_nonlight p A idx) (A_nonlight p A idx)
  have hLpos : (0 : Int) < p.L := by have := p.L_pos; omega
  have hvpos : (0 : Int) < p.v := by have := p.v_pos; omega
  -- Cauchy on t×t matrix M: (total M)^2 ≤ t^2 * rowEnergy M
  have hc1 := cauchy_int t (fun i => sumInt t (M i))
  have hc2 : sumInt t (fun i => sumInt t (M i) * sumInt t (M i)) ≤ (t : Int) * rowEnergy M := by
    unfold rowEnergy norm2 sq; rw [← sumInt_mul_left]
    exact sumInt_mono (fun i => cauchy_int t (M i))
  have hcsq : sq (total M) ≤ ((t : Int) * (t : Int)) * rowEnergy M := by
    have hm := Int.mul_le_mul_of_nonneg_left hc2 (by omega : 0 ≤ (t : Int))
    change total M * total M ≤ _ at hc1
    have ea : (t : Int) * ((t : Int) * rowEnergy M) = (t : Int) * (t : Int) * rowEnergy M := by ac_rfl
    unfold sq; omega
  have ht2 : (t : Int) * (t : Int) ≤ (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) := by
    have hm := Int.mul_le_mul ht_ub ht_ub (by omega)
      (Int.mul_nonneg (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 4) (by omega : (0 : Int) ≤ p.v))
    have hp : (p.L : Int) ^ 4 * (p.v : Int) * ((p.L : Int) ^ 4 * (p.v : Int)) =
        (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) := by
      have h8 := (int_pow_add (p.L : Int) 4 4).symm
      calc (p.L : Int) ^ 4 * (p.v : Int) * ((p.L : Int) ^ 4 * (p.v : Int))
          = ((p.L : Int) ^ 4 * (p.L : Int) ^ 4) * ((p.v : Int) * (p.v : Int)) := by ac_rfl
        _ = (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) := by rw [h8]
    omega
  have hen : rowEnergy M ≤ 9 * (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) :=
    j_TT_energy_le p A hcov ht_ub idx hinj hT
  have hsq : sq (total M) ≤ sq (3 * (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int))) := by
    have hm := Int.mul_le_mul ht2 hen (sumInt_nonneg (fun _ => norm_pos _))
      (Int.mul_nonneg (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 8) (int_sq_nonneg (p.v : Int)))
    have eR : (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) * (9 * (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int))) =
        sq (3 * (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int))) := by
      unfold sq
      have h33 : (3 : Int) * 3 = 9 := rfl
      have : 3 * (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) * (3 * (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int))) =
          (3 * 3) * ((p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int))) * ((p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int))) := by ac_rfl
      rw [this, h33]; ac_rfl
    omega
  exact (le_of_sq_le_sq
    (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 3) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 8)) (int_sq_nonneg (p.v : Int))) hsq).1

/-- Eq. (8): `L^1000 * ||C - f(P_T)||_F^2 ≤ v^2`. -/
theorem eq8_C_close_fP :
    (p.L : Int) ^ 1000 * rowEnergy (fun i j => C_mat p A idx i j - fPos (P_sub p A idx i j)) ≤
      (p.v : Int) * (p.v : Int) := by
  have hL : 1000 ≤ (p.L : Int) := by have := p.hL; omega
  have hLpos : (0 : Int) < p.L := by omega
  have hvpos : (0 : Int) < p.v := by have := p.v_pos; omega
  have hqpos : (0 : Int) < p.q := by have := p.q_pos; omega
  have hDpos : (0 : Int) < p.Dstar := by
    have := Nat.pow_pos (show 0 < p.r by have := p.r_ge_600; omega) (n := 275)
    unfold Params.Dstar; omega
  -- Split ||C - f(P)||_F^2 into diagonal (i = j) + off-diagonal (i ≠ j, P > 0)
  let jTT := mixed (A_nonlight p A idx) (A_nonlight p A idx)
  have hsplit : rowEnergy (fun i j => C_mat p A idx i j - fPos (P_sub p A idx i j)) ≤
      2 * sumInt t (fun i => sumInt t (fun j =>
        if i = j then 0 else (m_arr A (idx i) (idx j) - jTT i j) * (m_arr A (idx i) (idx j) - 1))) +
      2 * sumInt t (fun i => sumInt t (fun j =>
        if i = j then 0 else (jTT i j - J_prime p A idx i j) * (m_arr A (idx i) (idx j) - 1))) +
      (t : Int) * sq ((p.M : Int) + 2) := by
    -- Pointwise on (i, j)
    have hpt : ∀ i j : Fin t,
        sq (C_mat p A idx i j - fPos (P_sub p A idx i j)) ≤
        2 * (if i = j then 0 else (m_arr A (idx i) (idx j) - jTT i j) * (m_arr A (idx i) (idx j) - 1)) +
        2 * (if i = j then 0 else (jTT i j - J_prime p A idx i j) * (m_arr A (idx i) (idx j) - 1)) +
        (if i = j then sq ((p.M : Int) + 2) else 0) := by
      intro i j
      -- Helper: 0 ≤ J' i j ≤ jTT i j ≤ m_{idx i, idx j}
      have hJ_le_j : 0 ≤ J_prime p A idx i j ∧ J_prime p A idx i j ≤ jTT i j := by
        constructor
        · unfold J_prime mixed F_mat A_nonlight B_arr ind
          apply sumInt_nonneg; intro bIdx
          by_cases h1 : isLeftBlk p A idx bIdx <;>
          by_cases h2 : isNonLight p A (blkCol p bIdx) (blkSym p bIdx) <;>
          by_cases h3 : A (idx i) (blkCol p bIdx) = blkSym p bIdx <;>
          by_cases h4 : A (idx j) (blkCol p bIdx) = blkSym p bIdx <;> simp [h1, h2, h3, h4]
        · dsimp only [jTT]; unfold J_prime mixed F_mat A_nonlight B_arr ind
          apply sumInt_mono; intro bIdx
          by_cases h1 : isLeftBlk p A idx bIdx <;>
          by_cases h2 : isNonLight p A (blkCol p bIdx) (blkSym p bIdx) <;>
          by_cases h3 : A (idx i) (blkCol p bIdx) = blkSym p bIdx <;>
          by_cases h4 : A (idx j) (blkCol p bIdx) = blkSym p bIdx <;> simp [h1, h2, h3, h4]
      have hj_le_m : jTT i j ≤ m_arr A (idx i) (idx j) := by
        rw [m_eq_BBt A (idx i) (idx j), ← sumInt_flatten_blk p (fun c a => B_arr A (idx i) c a * B_arr A (idx j) c a)]
        dsimp only [jTT]; unfold mixed A_nonlight B_arr ind
        apply sumInt_mono; intro bIdx
        by_cases h1 : isNonLight p A (blkCol p bIdx) (blkSym p bIdx) <;>
        by_cases h2 : A (idx i) (blkCol p bIdx) = blkSym p bIdx <;>
        by_cases h3 : A (idx j) (blkCol p bIdx) = blkSym p bIdx <;> simp [h1, h2, h3]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, Int.mul_zero, Int.add_zero, Int.zero_add]
        have hPii : P_sub p A idx i i = 1 := by
          unfold P_sub P_arr m_arr
          rw [if_pos rfl]
          have h1 : (fun c => ind (A (idx i) c = A (idx i) c)) = fun _ => 1 :=
            funext (fun _ => by unfold ind; simp)
          rw [h1, sumInt_const, Int.mul_one]; omega
        have hCii : C_mat p A idx i i = J_prime p A idx i i := by unfold C_mat; rw [hPii, if_pos (by omega)]
        have hfii : fPos (P_sub p A idx i i) = 2 := by rw [hPii]; decide
        have hjii_M : jTT i i ≤ (p.M : Int) := by
          dsimp only [jTT]; unfold mixed
          have hfn : (fun bIdx => A_nonlight p A idx i bIdx * A_nonlight p A idx i bIdx) =
              (fun bIdx => (fun c a => B_arr A (idx i) c a * nonLightInd p A c a) (blkCol p bIdx) (blkSym p bIdx)) := by
            funext bIdx; unfold A_nonlight nonLightInd B_arr ind
            by_cases h1 : isNonLight p A (blkCol p bIdx) (blkSym p bIdx) <;>
            by_cases h2 : A (idx i) (blkCol p bIdx) = blkSym p bIdx <;> simp [h1, h2]
          rw [hfn, sumInt_flatten_blk p (fun c a => B_arr A (idx i) c a * nonLightInd p A c a),
              sumInt_congr (fun c => sum_B_val A (idx i) c _)]
          exact nonLight_deg_le_M p A hcov (idx i) (hT i)
        rw [hCii, hfii]
        have hlo : -((p.M : Int) + 2) ≤ J_prime p A idx i i - 2 := by omega
        have hhi : J_prime p A idx i i - 2 ≤ (p.M : Int) + 2 := by omega
        unfold sq
        by_cases hs : 0 ≤ J_prime p A idx i i - 2
        · exact Int.mul_le_mul hhi hhi hs (by omega)
        · have hm := Int.mul_le_mul (by omega : -(J_prime p A idx i i - 2) ≤ (p.M : Int) + 2)
            (by omega : -(J_prime p A idx i i - 2) ≤ (p.M : Int) + 2) (by omega) (by omega)
          rw [Int.neg_mul_neg] at hm; exact hm
      · simp only [hij, ↓reduceIte, Int.add_zero]
        have hne : idx i ≠ idx j := fun h => hij (hinj i j h)
        have hP_eq : P_sub p A idx i j = m_arr A (idx i) (idx j) - 1 := by
          unfold P_sub P_arr; rw [if_neg hne]; omega
        by_cases hpos : 0 < P_sub p A idx i j
        · have hC : C_mat p A idx i j = J_prime p A idx i j := by unfold C_mat; rw [if_pos hpos]
          have hf : fPos (P_sub p A idx i j) = m_arr A (idx i) (idx j) := by
            unfold fPos; rw [if_pos hpos, hP_eq]; omega
          rw [hC, hf]
          -- (J' - m)^2 = (m - J')^2 ≤ 2 * (m - J') * (m - 1) since 0 ≤ m - J' ≤ m ≤ 2(m - 1) (as m ≥ 2!)
          have _hm2 : 2 ≤ m_arr A (idx i) (idx j) := by omega
          have hdiff_le : m_arr A (idx i) (idx j) - J_prime p A idx i j ≤ 2 * (m_arr A (idx i) (idx j) - 1) := by omega
          have hdiff_nn : 0 ≤ m_arr A (idx i) (idx j) - J_prime p A idx i j := by omega
          have hsq_eq : sq (J_prime p A idx i j - m_arr A (idx i) (idx j)) =
              (m_arr A (idx i) (idx j) - J_prime p A idx i j) * (m_arr A (idx i) (idx j) - J_prime p A idx i j) := by
            unfold sq; have : J_prime p A idx i j - m_arr A (idx i) (idx j) = -(m_arr A (idx i) (idx j) - J_prime p A idx i j) := by omega
            rw [this, Int.neg_mul_neg]
          rw [hsq_eq]
          have hmul := Int.mul_le_mul_of_nonneg_left hdiff_le hdiff_nn
          have hsp : (m_arr A (idx i) (idx j) - J_prime p A idx i j) * (2 * (m_arr A (idx i) (idx j) - 1)) =
              2 * ((m_arr A (idx i) (idx j) - jTT i j) * (m_arr A (idx i) (idx j) - 1)) +
              2 * ((jTT i j - J_prime p A idx i j) * (m_arr A (idx i) (idx j) - 1)) := by
            have hd : m_arr A (idx i) (idx j) - J_prime p A idx i j =
                (m_arr A (idx i) (idx j) - jTT i j) + (jTT i j - J_prime p A idx i j) := by omega
            rw [hd, Int.add_mul]
            have e1 : (m_arr A (idx i) (idx j) - jTT i j) * (2 * (m_arr A (idx i) (idx j) - 1)) =
                2 * ((m_arr A (idx i) (idx j) - jTT i j) * (m_arr A (idx i) (idx j) - 1)) := by ac_rfl
            have e2 : (jTT i j - J_prime p A idx i j) * (2 * (m_arr A (idx i) (idx j) - 1)) =
                2 * ((jTT i j - J_prime p A idx i j) * (m_arr A (idx i) (idx j) - 1)) := by ac_rfl
            omega
          omega
        · -- P ≤ 0: C = 0, fPos = 0, LHS = 0; RHS ≥ 0 (since m = 0 → J' = jTT = m = 0; m = 1 → m - 1 = 0!)
          have hC : C_mat p A idx i j = 0 := by unfold C_mat; rw [if_neg hpos]
          have hf : fPos (P_sub p A idx i j) = 0 := by unfold fPos; rw [if_neg hpos]
          rw [hC, hf]; simp only [Int.sub_self, sq, Int.mul_zero]
          have hm_nn : 0 ≤ m_arr A (idx i) (idx j) := by
            unfold m_arr; exact sumInt_nonneg (fun _ => by unfold ind; split <;> omega)
          by_cases hm0 : m_arr A (idx i) (idx j) = 0
          · have hj0 : jTT i j = 0 := by omega
            have hJ0 : J_prime p A idx i j = 0 := by omega
            rw [hm0, hj0, hJ0]; decide
          · have hm1 : m_arr A (idx i) (idx j) = 1 := by omega
            rw [hm1]; simp only [Int.sub_self, Int.mul_zero, Int.add_zero]; exact Int.le_refl 0
    have hsum := sumInt_mono (fun i => sumInt_mono (fun j => hpt i j))
    simp only [sumInt_add, sumInt_mul_left] at hsum
    have hdiag : sumInt t (fun i => sumInt t (fun j => if i = j then sq ((p.M : Int) + 2) else 0)) =
        (t : Int) * sq ((p.M : Int) + 2) := by
      rw [sumInt_congr (fun i => sumInt_delta_sym i (fun _ => sq ((p.M : Int) + 2))), sumInt_const]
    rw [hdiag] at hsum; exact hsum
  -- Term 1 (light): L^2200 * (2 * light_sum) ≤ 4 * L^6 * v^2
  have hT1 : (p.L : Int) ^ 2200 * (2 * sumInt t (fun i => sumInt t (fun j =>
      if i = j then 0 else (m_arr A (idx i) (idx j) - jTT i j) * (m_arr A (idx i) (idx j) - 1)))) ≤
      4 * (p.L : Int) ^ 6 * ((p.v : Int) * (p.v : Int)) := by
    have hrow : ∀ i : Fin t, (p.L : Int) ^ 2200 * sumInt t (fun j =>
        if i = j then 0 else (m_arr A (idx i) (idx j) - jTT i j) * (m_arr A (idx i) (idx j) - 1)) ≤
        2 * (p.L : Int) ^ 2 * (p.v : Int) := by
      intro i
      let j_row : Fin p.N → Int := fun s =>
        sumInt (p.v + 2) (fun c => nonLightInd p A c (A (idx i) c) * ind (A (idx i) c = A s c))
      have hj_eq : ∀ j : Fin t, jTT i j = j_row (idx j) := by
        intro j; dsimp only [jTT, j_row]; unfold mixed
        have hfn : (fun bIdx => A_nonlight p A idx i bIdx * A_nonlight p A idx j bIdx) =
            (fun bIdx => (fun c a => nonLightInd p A c a * (B_arr A (idx i) c a * B_arr A (idx j) c a))
              (blkCol p bIdx) (blkSym p bIdx)) := by
          funext bIdx; unfold A_nonlight nonLightInd B_arr ind
          by_cases h1 : isNonLight p A (blkCol p bIdx) (blkSym p bIdx) <;>
          by_cases h2 : A (idx i) (blkCol p bIdx) = blkSym p bIdx <;>
          by_cases h3 : A (idx j) (blkCol p bIdx) = blkSym p bIdx <;> simp [h1, h2, h3]
        rw [hfn, sumInt_flatten_blk p (fun c a => nonLightInd p A c a * (B_arr A (idx i) c a * B_arr A (idx j) c a))]
        apply sumInt_congr; intro c
        have hc : (fun a => nonLightInd p A c a * (B_arr A (idx i) c a * B_arr A (idx j) c a)) =
            (fun a => B_arr A (idx i) c a * (nonLightInd p A c a * B_arr A (idx j) c a)) :=
          funext (fun a => by rw [← Int.mul_assoc, Int.mul_comm (nonLightInd p A c a), Int.mul_assoc])
        rw [hc, sum_B_val]
        congr 1; unfold B_arr ind
        by_cases h : A (idx i) c = A (idx j) c
        · simp [h]
        · have h' : A (idx j) c ≠ A (idx i) c := fun he => h he.symm; simp [h, h']
      have hle_N : sumInt t (fun j => if i = j then 0 else (m_arr A (idx i) (idx j) - jTT i j) * (m_arr A (idx i) (idx j) - 1)) ≤
          sumInt p.N (fun s => if s = idx i then 0 else (m_arr A (idx i) s - j_row s) * (m_arr A (idx i) s - 1)) := by
        have heq_f : ∀ j : Fin t, (if i = j then (0 : Int) else (m_arr A (idx i) (idx j) - jTT i j) * (m_arr A (idx i) (idx j) - 1)) =
            (if idx j = idx i then 0 else (m_arr A (idx i) (idx j) - j_row (idx j)) * (m_arr A (idx i) (idx j) - 1)) := by
          intro j; rw [hj_eq j]
          by_cases h : i = j
          · subst h; simp
          · have hne : idx j ≠ idx i := fun he => h (hinj j i he).symm
            rw [if_neg h, if_neg hne]
        rw [sumInt_congr heq_f]
        apply sumInt_inj_le idx hinj
        intro s
        by_cases hs : s = idx i
        · rw [if_pos hs]; exact Int.le_refl 0
        · rw [if_neg hs]
          have h1 : 0 ≤ m_arr A (idx i) s - j_row s := by
            dsimp only [j_row]; unfold m_arr; rw [← sumInt_sub]
            apply sumInt_nonneg; intro c
            unfold nonLightInd ind; split <;> (split <;> omega)
          by_cases hm0 : m_arr A (idx i) s = 0
          · have hj0 : j_row s = 0 := by
              have hnn : 0 ≤ j_row s := sumInt_nonneg (fun c => by unfold nonLightInd ind; split <;> (split <;> omega))
              omega
            rw [hm0, hj0]; decide
          · have hm_nn : 0 ≤ m_arr A (idx i) s := sumInt_nonneg (fun _ => by unfold ind; split <;> omega)
            exact Int.mul_nonneg h1 (by omega)
      have hbd := light_pair_bound_on_G p A hcov (idx i) (hT i)
      have hq3v : (p.q : Int) ^ 3 ≤ (p.v : Int) := by have := p.q3_le_v; rw [← cast_nat_pow]; omega
      have hmv := Int.mul_le_mul_of_nonneg_left hq3v
        (Int.mul_nonneg (by omega : (0 : Int) ≤ 2) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 2))
      have hm := Int.mul_le_mul_of_nonneg_left hle_N (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 2200)
      exact Int.le_trans hm (Int.le_trans hbd hmv)
    have hsum := sumInt_mono hrow
    rw [sumInt_mul_left, sumInt_const] at hsum
    have h2 := Int.mul_le_mul_of_nonneg_left hsum (by omega : (0 : Int) ≤ 2)
    have ht_m := Int.mul_le_mul_of_nonneg_right ht_ub
      (Int.mul_nonneg (by omega : (0 : Int) ≤ 4) (Int.mul_nonneg (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 2) (by omega : 0 ≤ (p.v : Int))))
    have hp6 : (p.L : Int) ^ 4 * (p.L : Int) ^ 2 = (p.L : Int) ^ 6 := (int_pow_add (p.L : Int) 4 2).symm
    generalize _h22 : (p.L : Int) ^ 2200 = L22 at h2 ⊢
    have eL : L22 * (2 * sumInt t (fun i => sumInt t (fun j =>
        if i = j then 0 else (m_arr A (idx i) (idx j) - jTT i j) * (m_arr A (idx i) (idx j) - 1)))) =
        2 * (L22 * sumInt t (fun i => sumInt t (fun j =>
        if i = j then 0 else (m_arr A (idx i) (idx j) - jTT i j) * (m_arr A (idx i) (idx j) - 1)))) := by ac_rfl
    have eM : 2 * ((t : Int) * (2 * (p.L : Int) ^ 2 * (p.v : Int))) =
        (t : Int) * (4 * ((p.L : Int) ^ 2 * (p.v : Int))) := by
      have : 2 * ((t : Int) * (2 * (p.L : Int) ^ 2 * (p.v : Int))) =
          (t : Int) * ((2 * 2) * ((p.L : Int) ^ 2 * (p.v : Int))) := by ac_rfl
      rw [this]; rfl
    have eR : (p.L : Int) ^ 4 * (p.v : Int) * (4 * ((p.L : Int) ^ 2 * (p.v : Int))) =
        4 * (p.L : Int) ^ 6 * ((p.v : Int) * (p.v : Int)) := by
      rw [← hp6]; ac_rfl
    omega
  -- Term 2 (removed blocks): Dstar * (2 * removed_sum) ≤ 6 * L^10 * q^2 * v^2
  have hT2 : (p.Dstar : Int) * (2 * sumInt t (fun i => sumInt t (fun j =>
      if i = j then 0 else (jTT i j - J_prime p A idx i j) * (m_arr A (idx i) (idx j) - 1)))) ≤
      6 * (p.L : Int) ^ 10 * (p.q : Int) ^ 2 * ((p.v : Int) * (p.v : Int)) := by
    -- Express jTT i j - J' i j = ∑_{bIdx removed} A_nonlight i bIdx * A_nonlight j bIdx
    have hrem_swap : sumInt t (fun i => sumInt t (fun j =>
        if i = j then 0 else (jTT i j - J_prime p A idx i j) * (m_arr A (idx i) (idx j) - 1))) =
        sumInt ((p.v + 2) * p.v) (fun bIdx =>
          if ¬ isLeftBlk p A idx bIdx then
            sumInt t (fun i => sumInt t (fun j =>
              if i = j then 0 else A_nonlight p A idx i bIdx * A_nonlight p A idx j bIdx * (m_arr A (idx i) (idx j) - 1)))
          else 0) := by
      have hdiff : ∀ i j, jTT i j - J_prime p A idx i j =
          sumInt ((p.v + 2) * p.v) (fun bIdx =>
            if ¬ isLeftBlk p A idx bIdx then A_nonlight p A idx i bIdx * A_nonlight p A idx j bIdx else 0) := by
        intro i j; dsimp only [jTT]; unfold J_prime mixed F_mat
        rw [← sumInt_sub]
        apply sumInt_congr; intro bIdx
        by_cases h : isLeftBlk p A idx bIdx <;> simp [h]
      have h1 : ∀ i j, (if i = j then (0 : Int) else (jTT i j - J_prime p A idx i j) * (m_arr A (idx i) (idx j) - 1)) =
          sumInt ((p.v + 2) * p.v) (fun bIdx =>
            if ¬ isLeftBlk p A idx bIdx then
              (if i = j then 0 else A_nonlight p A idx i bIdx * A_nonlight p A idx j bIdx * (m_arr A (idx i) (idx j) - 1))
            else 0) := by
        intro i j; by_cases hij : i = j
        · simp [hij, sumInt_zero]
        · simp only [hij, ↓reduceIte, hdiff i j, ← sumInt_mul_right]
          apply sumInt_congr; intro bIdx
          by_cases h : isLeftBlk p A idx bIdx <;> simp [h]
      rw [sumInt_congr (fun i => sumInt_congr (fun j => h1 i j))]
      rw [sumInt_congr (fun i => sumInt_swap t _ _), sumInt_swap]
      apply sumInt_congr; intro bIdx
      by_cases h : isLeftBlk p A idx bIdx
      · simp [h, sumInt_zero]
      · simp [h]
    rw [hrem_swap]
    -- For each removed block bIdx, apply DivClasses.removed_block_bound.
    let Tind : Fin p.N → Int := fun r => sumInt t (fun i => if idx i = r then 1 else 0)
    have hTind01 : ∀ r, Tind r = 0 ∨ Tind r = 1 := by
      intro r
      rcases exists_mem_or_none idx r with ⟨i0, hi0⟩ | hnone
      · right; dsimp only [Tind]
        have heq : (fun i => if idx i = r then (1 : Int) else 0) = (fun i => if i = i0 then 1 else 0) := by
          funext i; by_cases h : i = i0
          · subst h; rw [if_pos hi0, if_pos rfl]
          · rw [if_neg (fun he => h (hinj i i0 (he.trans hi0.symm))), if_neg h]
        rw [heq, sumInt_delta i0 (fun _ => 1)]
      · left; exact sumInt_eq_zero (fun i => if_neg (hnone i))
    have _hTind_idx : ∀ i : Fin t, Tind (idx i) = 1 := by
      intro i; dsimp only [Tind]
      have heq : (fun j => if idx j = idx i then (1 : Int) else 0) = (fun j => if j = i then 1 else 0) := by
        funext j; by_cases h : j = i
        · subst h; simp
        · rw [if_neg (fun he => h (hinj j i he)), if_neg h]
      rw [heq, sumInt_delta i (fun _ => 1)]
    have hTind_h : ∀ r, Tind r = 1 → h_arr A r ≤ (p.L : Int) ^ 2 * (p.q : Int) ^ 2 := by
      intro r hr
      rcases exists_mem_or_none idx r with ⟨i0, hi0⟩ | hnone
      · rw [← hi0]; exact (hT i0).1.1
      · exfalso
        have h0 : Tind r = 0 := sumInt_eq_zero (fun i => if_neg (hnone i))
        omega
    have hblk_bd : ∀ bIdx,
        (if ¬ isLeftBlk p A idx bIdx then
          sumInt t (fun i => sumInt t (fun j =>
            if i = j then 0 else A_nonlight p A idx i bIdx * A_nonlight p A idx j bIdx * (m_arr A (idx i) (idx j) - 1)))
        else 0) ≤
        ((p.L : Int) ^ 2 * (p.q : Int) ^ 2) * (if ¬ isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0) := by
      intro bIdx
      by_cases hrem : ¬ isLeftBlk p A idx bIdx
      · rw [if_pos hrem, if_pos hrem]
        by_cases hnl : isNonLight p A (blkCol p bIdx) (blkSym p bIdx)
        · have hrb := removed_block_bound A Tind hTind01 (blkCol p bIdx) (blkSym p bIdx)
            ((p.L : Int) ^ 2 * (p.q : Int) ^ 2) hTind_h (exc_nonneg A hcov)
            (fun c1 a1 c2 a2 hne => d_le_exc_right A hcov c1 c2 hne a1 a2)
          -- Match sum over t × t with sum over N × N weighted by Tind
          have hL_eq : sumInt t (fun i => sumInt t (fun j =>
              if i = j then 0 else A_nonlight p A idx i bIdx * A_nonlight p A idx j bIdx * (m_arr A (idx i) (idx j) - 1))) =
              sumInt p.N (fun r => sumInt p.N (fun s =>
                if r = s then 0 else (Tind r * B_arr A r (blkCol p bIdx) (blkSym p bIdx)) *
                  (Tind s * B_arr A s (blkCol p bIdx) (blkSym p bIdx)) * (m_arr A r s - 1))) := by
            have hTsum : ∀ g : Fin p.N → Int, sumInt t (fun i => g (idx i)) = sumInt p.N (fun r => Tind r * g r) := by
              intro g; dsimp only [Tind]
              have h1 : ∀ i, g (idx i) = sumInt p.N (fun r => (if idx i = r then (1 : Int) else 0) * g r) := by
                intro i
                have he : (fun r => (if idx i = r then (1 : Int) else 0) * g r) = (fun r => if idx i = r then g r else 0) := by
                  funext r; split <;> simp
                rw [he, sumInt_delta_sym (idx i) g]
              rw [sumInt_congr h1, sumInt_swap]
              apply sumInt_congr; intro r; rw [sumInt_mul_right]
            have hstep1 : ∀ i, sumInt t (fun j =>
                if i = j then 0 else A_nonlight p A idx i bIdx * A_nonlight p A idx j bIdx * (m_arr A (idx i) (idx j) - 1)) =
                sumInt p.N (fun s => Tind s * (if idx i = s then 0 else
                  B_arr A (idx i) (blkCol p bIdx) (blkSym p bIdx) * B_arr A s (blkCol p bIdx) (blkSym p bIdx) * (m_arr A (idx i) s - 1))) := by
              intro i
              have ha : sumInt t (fun j =>
                  if i = j then 0 else A_nonlight p A idx i bIdx * A_nonlight p A idx j bIdx * (m_arr A (idx i) (idx j) - 1)) =
                  sumInt t (fun j => (fun s => if idx i = s then 0 else
                    B_arr A (idx i) (blkCol p bIdx) (blkSym p bIdx) * B_arr A s (blkCol p bIdx) (blkSym p bIdx) * (m_arr A (idx i) s - 1)) (idx j)) := by
                apply sumInt_congr; intro j; unfold A_nonlight; rw [if_pos hnl, if_pos hnl]; dsimp only
                by_cases hij : i = j
                · subst hij; simp
                · rw [if_neg hij, if_neg (fun he => hij (hinj i j he))]
              rw [ha]
              exact hTsum (fun s => if idx i = s then 0 else
                B_arr A (idx i) (blkCol p bIdx) (blkSym p bIdx) * B_arr A s (blkCol p bIdx) (blkSym p bIdx) * (m_arr A (idx i) s - 1))
            rw [sumInt_congr hstep1]
            rw [hTsum (fun r => sumInt p.N (fun s => Tind s * (if r = s then 0 else
              B_arr A r (blkCol p bIdx) (blkSym p bIdx) * B_arr A s (blkCol p bIdx) (blkSym p bIdx) * (m_arr A r s - 1))))]
            apply sumInt_congr; intro r
            rw [← sumInt_mul_left]
            apply sumInt_congr; intro s
            by_cases hrs : r = s
            · simp [hrs]
            · rw [if_neg hrs, if_neg hrs]; ac_rfl
          have hR_eq : d_blk p A idx bIdx = sumInt p.N (fun r => Tind r * B_arr A r (blkCol p bIdx) (blkSym p bIdx)) := by
            unfold d_blk d_inc A_nonlight
            have h1 : ∀ i, (if isNonLight p A (blkCol p bIdx) (blkSym p bIdx) then B_arr A (idx i) (blkCol p bIdx) (blkSym p bIdx) else 0) =
                B_arr A (idx i) (blkCol p bIdx) (blkSym p bIdx) := fun i => if_pos hnl
            rw [sumInt_congr h1]
            have h2 : ∀ i, B_arr A (idx i) (blkCol p bIdx) (blkSym p bIdx) =
                sumInt p.N (fun r => (if idx i = r then (1 : Int) else 0) * B_arr A r (blkCol p bIdx) (blkSym p bIdx)) := by
              intro i
              have he : (fun r => (if idx i = r then (1 : Int) else 0) * B_arr A r (blkCol p bIdx) (blkSym p bIdx)) =
                  (fun r => if idx i = r then B_arr A r (blkCol p bIdx) (blkSym p bIdx) else 0) := by funext r; split <;> simp
              rw [he, sumInt_delta_sym (idx i)]
            rw [sumInt_congr h2, sumInt_swap]
            apply sumInt_congr; intro r; dsimp only [Tind]; rw [sumInt_mul_right]
          rw [hL_eq, hR_eq]; exact hrb
        · -- Light block: A_nonlight = 0, so LHS = 0 and d_blk = 0!
          have h0 : ∀ i, A_nonlight p A idx i bIdx = 0 := fun i => by unfold A_nonlight; rw [if_neg hnl]
          have hL0 : sumInt t (fun i => sumInt t (fun j =>
              if i = j then 0 else A_nonlight p A idx i bIdx * A_nonlight p A idx j bIdx * (m_arr A (idx i) (idx j) - 1))) = 0 :=
            sumInt_eq_zero (fun i => sumInt_eq_zero (fun j => by rw [h0 i]; split <;> simp))
          have hd0 : d_blk p A idx bIdx = 0 := sumInt_eq_zero (fun i => h0 i)
          rw [hL0, hd0, Int.mul_zero]; exact Int.le_refl 0
      · rw [if_neg hrem, if_neg hrem, Int.mul_zero]; exact Int.le_refl 0
    -- Sum over bIdx and multiply by Dstar: Dstar * ∑_{rem} d_x ≤ ∑_{all} d_x^2 = total jTT ≤ 3 L^8 v^2
    have hrem_d : (p.Dstar : Int) * sumInt ((p.v + 2) * p.v) (fun bIdx =>
        if ¬ isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0) ≤
        3 * (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) := by
      have hpt : ∀ bIdx, (p.Dstar : Int) * (if ¬ isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0) ≤
          sq (d_blk p A idx bIdx) := by
        intro bIdx
        have hd_nn : 0 ≤ d_blk p A idx bIdx := by
          unfold d_blk d_inc A_nonlight B_arr ind
          apply sumInt_nonneg; intro i
          by_cases h1 : isNonLight p A (blkCol p bIdx) (blkSym p bIdx) <;>
          by_cases h2 : A (idx i) (blkCol p bIdx) = blkSym p bIdx <;> simp [h1, h2]
        by_cases hrem : ¬ isLeftBlk p A idx bIdx
        · rw [if_pos hrem]; unfold isLeftBlk at hrem; unfold sq
          exact Int.mul_le_mul_of_nonneg_right (by omega : (p.Dstar : Int) ≤ d_blk p A idx bIdx) hd_nn
        · rw [if_neg hrem, Int.mul_zero]; exact sq_pos _
      have hs := sumInt_mono hpt
      rw [sumInt_mul_left] at hs
      have hu2 : sumInt ((p.v + 2) * p.v) (fun bIdx => sq (d_blk p A idx bIdx)) = total jTT :=
        U2_eq_sum_j (A_nonlight p A idx)
      rw [hu2] at hs
      exact Int.le_trans hs (total_jTT_le p A hcov ht_ub idx hinj hT)
    have hsum_blk := sumInt_mono hblk_bd
    rw [sumInt_mul_left] at hsum_blk
    have hm1 := Int.mul_le_mul_of_nonneg_left hsum_blk (by omega : 0 ≤ 2 * (p.Dstar : Int))
    have hm2 := Int.mul_le_mul_of_nonneg_left hrem_d
      (Int.mul_nonneg (by omega : (0 : Int) ≤ 2)
        (Int.mul_nonneg (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 2) (int_pow_nonneg (by omega : (0 : Int) ≤ p.q) 2)))
    have hp10 : (p.L : Int) ^ 2 * (p.L : Int) ^ 8 = (p.L : Int) ^ 10 := (int_pow_add (p.L : Int) 2 8).symm
    have eL : (p.Dstar : Int) * (2 * sumInt ((p.v + 2) * p.v) (fun bIdx =>
        if ¬ isLeftBlk p A idx bIdx then
          sumInt t (fun i => sumInt t (fun j =>
            if i = j then 0 else A_nonlight p A idx i bIdx * A_nonlight p A idx j bIdx * (m_arr A (idx i) (idx j) - 1)))
        else 0)) =
        2 * (p.Dstar : Int) * sumInt ((p.v + 2) * p.v) (fun bIdx =>
        if ¬ isLeftBlk p A idx bIdx then
          sumInt t (fun i => sumInt t (fun j =>
            if i = j then 0 else A_nonlight p A idx i bIdx * A_nonlight p A idx j bIdx * (m_arr A (idx i) (idx j) - 1)))
        else 0) := by rw [← Int.mul_assoc, Int.mul_comm (p.Dstar : Int) 2]
    have eM : 2 * (p.Dstar : Int) * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2 *
        sumInt ((p.v + 2) * p.v) (fun bIdx => if ¬ isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0)) =
        2 * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2) * ((p.Dstar : Int) *
          sumInt ((p.v + 2) * p.v) (fun bIdx => if ¬ isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0)) := by
      generalize sumInt ((p.v + 2) * p.v) (fun bIdx => if ¬ isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0) = Sd
      ac_rfl
    have eR : 2 * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2) * (3 * (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int))) =
        6 * (p.L : Int) ^ 10 * (p.q : Int) ^ 2 * ((p.v : Int) * (p.v : Int)) := by
      have : 2 * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2) * (3 * (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int))) =
          (2 * 3) * ((p.L : Int) ^ 2 * (p.L : Int) ^ 8) * (p.q : Int) ^ 2 * ((p.v : Int) * (p.v : Int)) := by ac_rfl
      rw [this, hp10]; rfl
    omega
  -- Now compare all 3 terms against v^2 / L^1000.
  -- Each of the 3 terms * 3 * L^1000 ≤ v^2.
  have h1_le : 3 * (p.L : Int) ^ 1000 * (2 * sumInt t (fun i => sumInt t (fun j =>
      if i = j then 0 else (m_arr A (idx i) (idx j) - jTT i j) * (m_arr A (idx i) (idx j) - 1)))) ≤
      (p.v : Int) * (p.v : Int) := by
    -- Multiply by L^1200 > 0: L^1200 * (3 * L^1000 * X) = 3 * (L^2200 * X) ≤ 12 * L^6 * v^2 ≤ L^1200 * v^2
    have hm := Int.mul_le_mul_of_nonneg_left hT1 (by omega : (0 : Int) ≤ 3)
    have h12 : 12 * (p.L : Int) ^ 6 ≤ (p.L : Int) ^ 1200 := by
      have hp : (p.L : Int) ^ 1200 = (p.L : Int) ^ 1194 * (p.L : Int) ^ 6 := int_pow_add (p.L : Int) 1194 6
      have h1 : 12 ≤ (p.L : Int) ^ 1194 := Int.le_trans (by omega : 12 ≤ (p.L : Int)) (int_le_pow_L p (by decide))
      rw [hp]; exact Int.mul_le_mul_of_nonneg_right h1 (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 6)
    have h12v := Int.mul_le_mul_of_nonneg_right h12 (int_sq_nonneg (p.v : Int))
    have hp22 : (p.L : Int) ^ 1200 * (p.L : Int) ^ 1000 = (p.L : Int) ^ 2200 := (int_pow_add (p.L : Int) 1200 1000).symm
    have hcancel : (p.L : Int) ^ 1200 * (3 * (p.L : Int) ^ 1000 * (2 * sumInt t (fun i => sumInt t (fun j =>
        if i = j then 0 else (m_arr A (idx i) (idx j) - jTT i j) * (m_arr A (idx i) (idx j) - 1))))) ≤
        (p.L : Int) ^ 1200 * ((p.v : Int) * (p.v : Int)) := by
      generalize _h1200 : (p.L : Int) ^ 1200 = L1200 at h12v hp22 ⊢
      generalize _h1000 : (p.L : Int) ^ 1000 = L1000 at hp22 ⊢
      generalize _h2200 : (p.L : Int) ^ 2200 = L2200 at hm hp22
      have eL : L1200 * (3 * L1000 * (2 * sumInt t (fun i => sumInt t (fun j =>
          if i = j then 0 else (m_arr A (idx i) (idx j) - jTT i j) * (m_arr A (idx i) (idx j) - 1))))) =
          3 * ((L1200 * L1000) * (2 * sumInt t (fun i => sumInt t (fun j =>
          if i = j then 0 else (m_arr A (idx i) (idx j) - jTT i j) * (m_arr A (idx i) (idx j) - 1))))) := by ac_rfl
      have eR : 3 * (4 * (p.L : Int) ^ 6 * ((p.v : Int) * (p.v : Int))) =
          12 * (p.L : Int) ^ 6 * ((p.v : Int) * (p.v : Int)) := by
        have : 3 * (4 * (p.L : Int) ^ 6 * ((p.v : Int) * (p.v : Int))) =
            (3 * 4) * (p.L : Int) ^ 6 * ((p.v : Int) * (p.v : Int)) := by ac_rfl
        rw [this]; rfl
      rw [eL, hp22]; omega
    exact Int.le_of_mul_le_mul_left hcancel (int_pow_pos hLpos 1200)
  have h2_le : 3 * (p.L : Int) ^ 1000 * (2 * sumInt t (fun i => sumInt t (fun j =>
      if i = j then 0 else (jTT i j - J_prime p A idx i j) * (m_arr A (idx i) (idx j) - 1)))) ≤
      (p.v : Int) * (p.v : Int) := by
    -- Multiply by Dstar > 0: Dstar * 3 * L^1000 * Y ≤ 18 * L^1010 * q^2 * v^2 ≤ Dstar * v^2 (since Dstar = q^2 * r^75!)
    have hm := Int.mul_le_mul_of_nonneg_left hT2
      (Int.mul_nonneg (by omega : (0 : Int) ≤ 3) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 1000))
    have hr75 : 18 * (p.L : Int) ^ 1010 ≤ (p.r : Int) ^ 75 := by
      have h1 : 18 * (p.L : Int) ^ 1010 ≤ (p.L : Int) ^ 2000 := by
        have hp : (p.L : Int) ^ 2000 = (p.L : Int) ^ 990 * (p.L : Int) ^ 1010 := int_pow_add (p.L : Int) 990 1010
        have h18 : 18 ≤ (p.L : Int) ^ 990 := Int.le_trans (by omega : 18 ≤ (p.L : Int)) (int_le_pow_L p (by decide))
        rw [hp]; exact Int.mul_le_mul_of_nonneg_right h18 (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 1010)
      have h2 : (p.L : Int) ^ 2000 ≤ (p.r : Int) := by have := p.L2000_le_r; rw [← cast_nat_pow]; omega
      have h3 : (p.r : Int) ≤ (p.r : Int) ^ 75 := by
        have hr1 : 1 ≤ p.r := by have := p.r_ge_600; omega
        have := nat_pow_le_pow_right hr1 (m := 1) (n := 75) (by decide)
        rw [Nat.pow_one] at this; rw [← cast_nat_pow]; omega
      omega
    have hD_eq : (p.q : Int) ^ 2 * (p.r : Int) ^ 75 = (p.Dstar : Int) := by
      have := p.q2_mul_r75
      rw [← cast_nat_pow, ← cast_nat_pow, ← Int.ofNat_mul, this]
    have h18D : 18 * (p.L : Int) ^ 1010 * (p.q : Int) ^ 2 ≤ (p.Dstar : Int) := by
      have hm1 := Int.mul_le_mul_of_nonneg_left hr75 (int_pow_nonneg (by omega : (0 : Int) ≤ p.q) 2)
      rw [hD_eq] at hm1
      generalize (p.L : Int) ^ 1010 = L1010 at hm1 ⊢
      have : 18 * L1010 * (p.q : Int) ^ 2 = (p.q : Int) ^ 2 * (18 * L1010) := by ac_rfl
      omega
    have h18Dv := Int.mul_le_mul_of_nonneg_right h18D (int_sq_nonneg (p.v : Int))
    have hp1010 : (p.L : Int) ^ 1000 * (p.L : Int) ^ 10 = (p.L : Int) ^ 1010 := (int_pow_add (p.L : Int) 1000 10).symm
    have hcancel : (p.Dstar : Int) * (3 * (p.L : Int) ^ 1000 * (2 * sumInt t (fun i => sumInt t (fun j =>
        if i = j then 0 else (jTT i j - J_prime p A idx i j) * (m_arr A (idx i) (idx j) - 1))))) ≤
        (p.Dstar : Int) * ((p.v : Int) * (p.v : Int)) := by
      generalize _h1000 : (p.L : Int) ^ 1000 = L1000 at hm hp1010 ⊢
      generalize h1010 : (p.L : Int) ^ 1010 = L1010 at h18Dv hp1010
      have eL : (p.Dstar : Int) * (3 * L1000 * (2 * sumInt t (fun i => sumInt t (fun j =>
          if i = j then 0 else (jTT i j - J_prime p A idx i j) * (m_arr A (idx i) (idx j) - 1))))) =
          3 * L1000 * ((p.Dstar : Int) * (2 * sumInt t (fun i => sumInt t (fun j =>
          if i = j then 0 else (jTT i j - J_prime p A idx i j) * (m_arr A (idx i) (idx j) - 1))))) := by ac_rfl
      have eR : 3 * L1000 * (6 * (p.L : Int) ^ 10 * (p.q : Int) ^ 2 * ((p.v : Int) * (p.v : Int))) =
          18 * (L1000 * (p.L : Int) ^ 10) * (p.q : Int) ^ 2 * ((p.v : Int) * (p.v : Int)) := by
        have : 3 * L1000 * (6 * (p.L : Int) ^ 10 * (p.q : Int) ^ 2 * ((p.v : Int) * (p.v : Int))) =
            (3 * 6) * (L1000 * (p.L : Int) ^ 10) * (p.q : Int) ^ 2 * ((p.v : Int) * (p.v : Int)) := by ac_rfl
        rw [this]; rfl
      rw [eL]; rw [eR, hp1010] at hm; omega
    exact Int.le_of_mul_le_mul_left hcancel hDpos
  have h3_le : 3 * (p.L : Int) ^ 1000 * ((t : Int) * sq ((p.M : Int) + 2)) ≤ (p.v : Int) * (p.v : Int) := by
    -- M + 2 ≤ 2 M, so 3 * L^1000 * t * (M+2)^2 ≤ 12 * L^5408 * q^2 * v ≤ v^2 (since 12 * L^5408 ≤ q!)
    have hM_ge2 : 2 ≤ (p.M : Int) := by
      unfold Params.M
      have h1 : 1 ≤ p.L ^ 2202 := p.L_pow_ge_one 2202
      have h2 : 2 ≤ p.q := by
        have := Nat.le_trans (p.L_pow_mono (m := 1) (n := 100000) (by decide)) p.L100000_le_q
        rw [Nat.pow_one] at this; have := p.hL; omega
      have := Nat.mul_le_mul h1 h2; omega
    have hM2_le : sq ((p.M : Int) + 2) ≤ 4 * ((p.L : Int) ^ 4404 * ((p.q : Int) * (p.q : Int))) := by
      have h1 : (p.M : Int) + 2 ≤ 2 * (p.M : Int) := by omega
      have h2 := Int.mul_le_mul h1 h1 (by omega) (by omega)
      have hM_eq : (p.M : Int) = (p.L : Int) ^ 2202 * (p.q : Int) := by
        unfold Params.M; rw [Int.ofNat_mul, cast_nat_pow]
      have hp : (p.L : Int) ^ 2202 * (p.L : Int) ^ 2202 = (p.L : Int) ^ 4404 := (int_pow_add (p.L : Int) 2202 2202).symm
      unfold sq; rw [hM_eq] at h2 ⊢
      generalize (p.L : Int) ^ 2202 = L2 at h2 hp ⊢
      generalize (p.L : Int) ^ 4404 = L4 at hp ⊢
      have eR : 2 * (L2 * (p.q : Int)) * (2 * (L2 * (p.q : Int))) = 4 * ((L2 * L2) * ((p.q : Int) * (p.q : Int))) := by
        have : 2 * (L2 * (p.q : Int)) * (2 * (L2 * (p.q : Int))) = (2 * 2) * ((L2 * L2) * ((p.q : Int) * (p.q : Int))) := by ac_rfl
        rw [this]; rfl
      rw [eR, hp] at h2; exact h2
    have h12q : 12 * (p.L : Int) ^ 5408 ≤ (p.q : Int) := by
      have hp : (p.L : Int) ^ 5410 = (p.L : Int) ^ 2 * (p.L : Int) ^ 5408 := int_pow_add (p.L : Int) 2 5408
      have h12 : 12 ≤ (p.L : Int) ^ 2 := by
        have : (p.L : Int) ^ 2 = (p.L : Int) * (p.L : Int) := by simp [Int.pow_succ, int_pow_zero]
        have := Int.mul_le_mul hL hL (by omega) (by omega); omega
      have h1 := Int.mul_le_mul_of_nonneg_right h12 (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 5408)
      have h2 : (p.L : Int) ^ 5410 ≤ (p.q : Int) := by
        have := Nat.le_trans (p.L_pow_mono (m := 5410) (n := 100000) (by decide)) p.L100000_le_q
        rw [← cast_nat_pow]; omega
      omega
    have hq3v : (p.q : Int) * ((p.q : Int) * (p.q : Int)) ≤ (p.v : Int) := by
      have hq3 : ((p.q ^ 3 : Nat) : Int) ≤ (p.v : Int) := by have := p.q3_le_v; omega
      rw [cast_nat_pow] at hq3
      have hp : (p.q : Int) ^ 3 = (p.q : Int) * ((p.q : Int) * (p.q : Int)) := by simp [Int.pow_succ, int_pow_zero]; ac_rfl
      omega
    have hm_t := Int.mul_le_mul ht_ub hM2_le (sq_pos _)
      (Int.mul_nonneg (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 4) (by omega : (0 : Int) ≤ p.v))
    have hm3 := Int.mul_le_mul_of_nonneg_left hm_t
      (Int.mul_nonneg (by omega : (0 : Int) ≤ 3) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 1000))
    have hm_q := Int.mul_le_mul_of_nonneg_right (Int.le_trans (Int.mul_le_mul_of_nonneg_right h12q (int_sq_nonneg (p.q : Int))) hq3v) (by omega : 0 ≤ (p.v : Int))
    have hp5408 : (p.L : Int) ^ 1000 * (p.L : Int) ^ 4 * (p.L : Int) ^ 4404 = (p.L : Int) ^ 5408 := by
      rw [← int_pow_add, ← int_pow_add]
    generalize _h1000 : (p.L : Int) ^ 1000 = L1000 at hm3 hp5408 ⊢
    generalize _h4404 : (p.L : Int) ^ 4404 = L4404 at hm3 hp5408
    generalize h5408 : (p.L : Int) ^ 5408 = L5408 at hm_q hp5408
    have eR : 3 * L1000 * ((p.L : Int) ^ 4 * (p.v : Int) * (4 * (L4404 * ((p.q : Int) * (p.q : Int))))) =
        12 * (L1000 * (p.L : Int) ^ 4 * L4404) * ((p.q : Int) * (p.q : Int)) * (p.v : Int) := by
      have : 3 * L1000 * ((p.L : Int) ^ 4 * (p.v : Int) * (4 * (L4404 * ((p.q : Int) * (p.q : Int))))) =
          (3 * 4) * (L1000 * (p.L : Int) ^ 4 * L4404) * ((p.q : Int) * (p.q : Int)) * (p.v : Int) := by ac_rfl
      rw [this]; rfl
    rw [eR, hp5408] at hm3; omega
  have hmul3 := Int.mul_le_mul_of_nonneg_left hsplit
    (Int.mul_nonneg (by omega : (0 : Int) ≤ 3) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 1000))
  rw [Int.mul_add, Int.mul_add] at hmul3
  generalize (p.L : Int) ^ 1000 = L1000 at hmul3 h1_le h2_le h3_le ⊢
  have e3 : 3 * L1000 * rowEnergy (fun i j => C_mat p A idx i j - fPos (P_sub p A idx i j)) =
      3 * (L1000 * rowEnergy (fun i j => C_mat p A idx i j - fPos (P_sub p A idx i j))) := Int.mul_assoc _ _ _
  omega

/-- Class-sum bound on `||Q F||_F^2` (Section 3, after Eq. 10):
    For any partition `lbl : Fin t → Nat` with `∀ i, lbl i < p.r`,
    `rowEnergy (cols (Q_of_lbl lbl) F_mat) ≤ sq (classMult lbl) * (3 * p.r * L^4 * v)`. -/
theorem QF_energy_le (lbl : Fin t → Nat) (hlbl : ∀ i, lbl i < p.r) :
    rowEnergy (cols (Q_of_lbl lbl) (F_mat p A idx)) ≤
      sq (classMult lbl) * (3 * (p.r : Int) * (p.L : Int) ^ 4 * (p.v : Int)) := by
  let n := classMult lbl
  let Q := Q_of_lbl lbl
  have qC := Q_of_lbl_classes lbl
  have hn_pos : 0 < n := classMult_pos lbl
  have hLpos : (0 : Int) < p.L := by have := p.L_pos; omega
  have hvpos : (0 : Int) < p.v := by have := p.v_pos; omega
  -- Step 1: rowEnergy (cols Q F) = n * ∑_{i, j} Q i j * J' i j
  have hQF_eq : rowEnergy (cols Q (F_mat p A idx)) =
      n * sumInt t (fun i => sumInt t (fun j => Q i j * J_prime p A idx i j)) := by
    unfold rowEnergy norm2 cols
    rw [sumInt_swap]
    have hcol : ∀ bIdx, sumInt t (fun i => sq (act Q (fun r => F_mat p A idx r bIdx) i)) =
        n * sumInt t (fun i => sumInt t (fun j => Q i j * (F_mat p A idx i bIdx * F_mat p A idx j bIdx))) := by
      intro bIdx
      have hc := compatible n Q Q qC.same qC.sym qC.sums (fun r => F_mat p A idx r bIdx)
      -- compatible: ∑_i (act Q a i * act Q a i) = ∑_i n * (act Q a i * a i)
      unfold sq
      rw [hc, sumInt_mul_left]
      congr 1
      apply sumInt_congr; intro i
      unfold act
      rw [← sumInt_mul_right]
      apply sumInt_congr; intro j; ac_rfl
    rw [sumInt_congr hcol, sumInt_mul_left]
    congr 1
    rw [sumInt_swap]
    apply sumInt_congr; intro i
    rw [sumInt_swap]
    apply sumInt_congr; intro j
    rw [sumInt_mul_left]; rfl
  rw [hQF_eq]
  -- Step 2: Partition sum over (i, j) by class c : Fin p.r
  have hpart : sumInt t (fun i => sumInt t (fun j => Q i j * J_prime p A idx i j)) =
      sumInt p.r (fun c => sumInt t (fun i => sumInt t (fun j =>
        if lbl i = c.val then Q i j * J_prime p A idx i j else 0))) := by
    apply Eq.symm
    rw [sumInt_swap]
    apply sumInt_congr; intro i
    rw [sumInt_swap]
    apply sumInt_congr; intro j
    let ci : Fin p.r := ⟨lbl i, hlbl i⟩
    have heq : (fun c : Fin p.r => if lbl i = c.val then Q i j * J_prime p A idx i j else 0) =
        (fun c : Fin p.r => if ci = c then Q i j * J_prime p A idx i j else 0) := by
      funext c; by_cases h : ci = c
      · subst h; simp
      · have hne : lbl i ≠ c.val := fun hv => h (Fin.ext hv)
        rw [if_neg hne, if_neg h]
    rw [heq, sumInt_delta_sym ci]
  rw [hpart, ← sumInt_mul_left]
  -- Step 3: Each class c contributes ≤ sq n * (3 * L^4 * v).
  have hJ'_en : rowEnergy (J_prime p A idx) ≤ 9 * (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) := by
    have hle : rowEnergy (J_prime p A idx) ≤ rowEnergy (mixed (A_nonlight p A idx) (A_nonlight p A idx)) := by
      apply sumInt_mono; intro i; apply sumInt_mono; intro j
      have hnn : 0 ≤ J_prime p A idx i j := by
        unfold J_prime mixed F_mat A_nonlight B_arr ind
        apply sumInt_nonneg; intro bIdx
        by_cases h1 : isLeftBlk p A idx bIdx <;>
        by_cases h2 : isNonLight p A (blkCol p bIdx) (blkSym p bIdx) <;>
        by_cases h3 : A (idx i) (blkCol p bIdx) = blkSym p bIdx <;>
        by_cases h4 : A (idx j) (blkCol p bIdx) = blkSym p bIdx <;> simp [h1, h2, h3, h4]
      have hent : J_prime p A idx i j ≤ mixed (A_nonlight p A idx) (A_nonlight p A idx) i j := by
        unfold J_prime mixed F_mat A_nonlight B_arr ind
        apply sumInt_mono; intro bIdx
        by_cases h1 : isLeftBlk p A idx bIdx <;>
        by_cases h2 : isNonLight p A (blkCol p bIdx) (blkSym p bIdx) <;>
        by_cases h3 : A (idx i) (blkCol p bIdx) = blkSym p bIdx <;>
        by_cases h4 : A (idx j) (blkCol p bIdx) = blkSym p bIdx <;> simp [h1, h2, h3, h4]
      exact Int.mul_le_mul hent hent hnn (Int.le_trans hnn hent)
    exact Int.le_trans hle (j_TT_energy_le p A hcov ht_ub idx hinj hT)
  have hcls_bd : ∀ c : Fin p.r,
      n * sumInt t (fun i => sumInt t (fun j => if lbl i = c.val then Q i j * J_prime p A idx i j else 0)) ≤
      sq n * (3 * (p.L : Int) ^ 4 * (p.v : Int)) := by
    intro c
    rcases exists_mem_or_none lbl c.val with ⟨i0, hi0⟩ | hnone
    · let sz := classSize lbl i0
      have hsz_pos : 0 < sz := classSize_pos lbl i0
      have hdvd : sz ∣ n := dvd_prodInt (classSize lbl) i0
      have hcancel : sz * (n / sz) = n := Int.mul_ediv_cancel' hdvd
      -- Rewrite sum over i, j in class c as (n / sz) * ∑_{i, j ∈ c} J' i j
      let inC : Fin t → Int := fun i => if lbl i = c.val then 1 else 0
      have hsum_eq : sumInt t (fun i => sumInt t (fun j => if lbl i = c.val then Q i j * J_prime p A idx i j else 0)) =
          (n / sz) * sumInt t (fun i => sumInt t (fun j => inC i * inC j * J_prime p A idx i j)) := by
        rw [← sumInt_mul_left]
        apply sumInt_congr; intro i
        rw [← sumInt_mul_left]
        apply sumInt_congr; intro j
        by_cases hi : lbl i = c.val
        · rw [if_pos hi]
          have hsz_i : classSize lbl i = sz := classSize_eq_of_lbl lbl (hi.trans hi0.symm)
          by_cases hj : lbl j = c.val
          · have hij : lbl i = lbl j := hi.trans hj.symm
            have hQij : Q i j = n / sz := by change (if lbl i = lbl j then n / classSize lbl i else 0) = _; rw [if_pos hij, hsz_i]
            have hci : inC i = 1 := if_pos hi
            have hcj : inC j = 1 := if_pos hj
            rw [hQij, hci, hcj, Int.one_mul, Int.one_mul]
          · have hij : lbl i ≠ lbl j := fun he => hj (he.symm.trans hi)
            have hQij : Q i j = 0 := by change (if lbl i = lbl j then n / classSize lbl i else 0) = _; rw [if_neg hij]
            have hcj : inC j = 0 := if_neg hj
            rw [hQij, hcj]; simp
        · rw [if_neg hi]; have hci : inC i = 0 := if_neg hi; rw [hci]; simp
      rw [hsum_eq]
      -- Prove sum_{i,j} inC i * inC j * J' i j ≤ sz * (3 L^4 v) by Cauchy on class c.
      have hsub_le : sumInt t (fun i => sumInt t (fun j => inC i * inC j * J_prime p A idx i j)) ≤
          sz * (3 * (p.L : Int) ^ 4 * (p.v : Int)) := by
        -- Enumerate class c via exists_subset_idx.
        rcases exists_subset_idx (fun i : Fin t => lbl i = c.val) with ⟨sc, cidx, _, _, _, hcsum⟩
        have hsc_eq : (sc : Int) = sz := by
          have h1 := hcsum (fun _ => (1 : Int))
          rw [sumInt_const, Int.mul_one] at h1
          rw [h1]; dsimp only [sz]; unfold classSize
          apply sumInt_congr; intro j
          by_cases hj : lbl j = c.val
          · rw [if_pos hj, if_pos (hi0.trans hj.symm)]
          · rw [if_neg hj, if_neg (fun he => hj (he.symm.trans hi0))]
        let Mc : Mat sc := fun a b => J_prime p A idx (cidx a) (cidx b)
        have htot_eq : sumInt t (fun i => sumInt t (fun j => inC i * inC j * J_prime p A idx i j)) = total Mc := by
          dsimp only [Mc]; unfold total
          rw [sumInt_congr (fun a => hcsum (fun j => J_prime p A idx (cidx a) j))]
          rw [hcsum (fun i => sumInt t (fun j => if lbl j = c.val then J_prime p A idx i j else 0))]
          apply sumInt_congr; intro i
          by_cases hi : lbl i = c.val
          · rw [if_pos hi]
            apply sumInt_congr; intro j
            by_cases hj : lbl j = c.val
            · rw [if_pos hj]; have h1 : inC i = 1 := if_pos hi; have h2 : inC j = 1 := if_pos hj; rw [h1, h2, Int.one_mul, Int.one_mul]
            · rw [if_neg hj]; have h2 : inC j = 0 := if_neg hj; rw [h2]; simp
          · rw [if_neg hi]; apply sumInt_eq_zero; intro j
            have h1 : inC i = 0 := if_neg hi; rw [h1]; simp
        have hMc_en : rowEnergy Mc ≤ rowEnergy (J_prime p A idx) := by
          dsimp only [Mc]; unfold rowEnergy norm2
          rw [sumInt_congr (fun a => hcsum (fun j => sq (J_prime p A idx (cidx a) j)))]
          rw [hcsum (fun i => sumInt t (fun j => if lbl j = c.val then sq (J_prime p A idx i j) else 0))]
          apply sumInt_mono; intro i
          by_cases hi : lbl i = c.val
          · rw [if_pos hi]; apply sumInt_mono; intro j; split
            · exact Int.le_refl _
            · exact sq_pos _
          · rw [if_neg hi]; exact sumInt_nonneg (fun _ => sq_pos _)
        -- Cauchy on Mc: sq (total Mc) ≤ sc^2 * rowEnergy Mc ≤ sz^2 * 9 L^8 v^2 = sq (sz * 3 L^4 v)
        have hc1 := cauchy_int sc (fun a => sumInt sc (Mc a))
        have hc2 : sumInt sc (fun a => sumInt sc (Mc a) * sumInt sc (Mc a)) ≤ (sc : Int) * rowEnergy Mc := by
          unfold rowEnergy norm2 sq; rw [← sumInt_mul_left]
          exact sumInt_mono (fun a => cauchy_int sc (Mc a))
        have hcsq : sq (total Mc) ≤ ((sc : Int) * (sc : Int)) * rowEnergy Mc := by
          have hm := Int.mul_le_mul_of_nonneg_left hc2 (by omega : 0 ≤ (sc : Int))
          change total Mc * total Mc ≤ _ at hc1
          have ea : (sc : Int) * ((sc : Int) * rowEnergy Mc) = (sc : Int) * (sc : Int) * rowEnergy Mc := by ac_rfl
          unfold sq; omega
        rw [hsc_eq] at hcsq
        have hsq_bd : sq (total Mc) ≤ sq (sz * (3 * (p.L : Int) ^ 4 * (p.v : Int))) := by
          have hm := Int.mul_le_mul_of_nonneg_left (Int.le_trans hMc_en hJ'_en) (int_sq_nonneg sz)
          have eR : sz * sz * (9 * (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int))) =
              sq (sz * (3 * (p.L : Int) ^ 4 * (p.v : Int))) := by
            unfold sq
            have hp8 : (p.L : Int) ^ 4 * (p.L : Int) ^ 4 = (p.L : Int) ^ 8 := (int_pow_add (p.L : Int) 4 4).symm
            have : sz * (3 * (p.L : Int) ^ 4 * (p.v : Int)) * (sz * (3 * (p.L : Int) ^ 4 * (p.v : Int))) =
                sz * sz * ((3 * 3) * ((p.L : Int) ^ 4 * (p.L : Int) ^ 4) * ((p.v : Int) * (p.v : Int))) := by ac_rfl
            rw [this, hp8]; rfl
          omega
        rw [htot_eq]
        exact (le_of_sq_le_sq (Int.mul_nonneg (by omega : 0 ≤ sz)
          (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 3) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 4)) (by omega : (0 : Int) ≤ p.v))) hsq_bd).1
      have hndiv_nn : 0 ≤ n / sz := Int.ediv_nonneg (by omega) (by omega)
      have hm := Int.mul_le_mul_of_nonneg_left hsub_le (Int.mul_nonneg (by omega : 0 ≤ n) hndiv_nn)
      have eL : n * (n / sz) * sumInt t (fun i => sumInt t (fun j => inC i * inC j * J_prime p A idx i j)) =
          n * ((n / sz) * sumInt t (fun i => sumInt t (fun j => inC i * inC j * J_prime p A idx i j))) := by ac_rfl
      have eR : n * (n / sz) * (sz * (3 * (p.L : Int) ^ 4 * (p.v : Int))) =
          sq n * (3 * (p.L : Int) ^ 4 * (p.v : Int)) := by
        unfold sq
        calc n * (n / sz) * (sz * (3 * (p.L : Int) ^ 4 * (p.v : Int)))
            = n * (sz * (n / sz)) * (3 * (p.L : Int) ^ 4 * (p.v : Int)) := by ac_rfl
          _ = n * n * (3 * (p.L : Int) ^ 4 * (p.v : Int)) := by rw [hcancel]
      omega
    · have h0 : sumInt t (fun i => sumInt t (fun j => if lbl i = c.val then Q i j * J_prime p A idx i j else 0)) = 0 :=
        sumInt_eq_zero (fun i => sumInt_eq_zero (fun j => if_neg (hnone i)))
      rw [h0, Int.mul_zero]
      exact Int.mul_nonneg (sq_pos n)
        (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 3) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 4)) (by omega : (0 : Int) ≤ p.v))
  have hsum := sumInt_mono hcls_bd
  rw [sumInt_const] at hsum
  have eR : (p.r : Int) * (sq n * (3 * (p.L : Int) ^ 4 * (p.v : Int))) =
      sq n * (3 * (p.r : Int) * (p.L : Int) ^ 4 * (p.v : Int)) := by ac_rfl
  change _ ≤ sq n * (3 * (p.r : Int) * (p.L : Int) ^ 4 * (p.v : Int))
  omega

/-- **Section 3 Main Theorem (Eq. 7)**:
    For every nonempty `T ⊆ G` (`t ≤ L^4 * v`),
    (a) `L^130 * #{(i, j) ∈ T^2 : P_{ij} > 0} ≤ v^2`, and
    (b) `L^62 * ∑_{x left} d_x^2 ≤ v^2` (where `∑_{x left} d_x^2 = total J_prime`). -/
theorem section3_bounds :
    (p.L : Int) ^ 130 * sumInt t (fun i => sumInt t (fun j => if 0 < P_sub p A idx i j then 1 else 0)) ≤
      (p.v : Int) * (p.v : Int) ∧
    (p.L : Int) ^ 62 * total (J_prime p A idx) ≤ (p.v : Int) * (p.v : Int) := by
  have hL : 1000 ≤ (p.L : Int) := by have := p.hL; omega
  have hLpos : (0 : Int) < p.L := by omega
  have hvpos : (0 : Int) < p.v := by have := p.v_pos; omega
  -- Get good partition from Section 2
  rcases exists_good_partition p A hcov ht_ub idx hinj hT with ⟨lbl, hlbl, hEq6⟩
  let n := classMult lbl
  let Q := Q_of_lbl lbl
  let R := complement n Q
  have qC := Q_of_lbl_classes lbl
  have hn_pos : 0 < n := classMult_pos lbl
  have hn_sq : 0 < sq n := Int.mul_pos hn_pos hn_pos
  have hEq8 := eq8_C_close_fP p A hcov ht_ub idx hinj hT
  -- Step 1: Eq. (9) -> L^134 * rowEnergy (rows R C) ≤ n^2 * v^2 (actually ≤ 9/L^2 * n^2 * v^2!)
  have hEq9 : (p.L : Int) ^ 134 * rowEnergy (rows R (C_mat p A idx)) ≤ sq n * ((p.v : Int) * (p.v : Int)) := by
    -- R C = R f(P) + R (C - f(P)) => ||R C||_F^2 ≤ 2 ||R f(P)||_F^2 + 2 n^2 ||C - f(P)||_F^2
    -- ≤ 8 ||R P||_F^2 + 2 n^2 ||C - f(P)||_F^2
    have htri : rowEnergy (rows R (C_mat p A idx)) ≤
        2 * rowEnergy (rows R (fun i j => fPos (P_sub p A idx i j))) +
        2 * rowEnergy (rows R (fun i j => C_mat p A idx i j - fPos (P_sub p A idx i j))) := by
      have hsq2 : ∀ x y : Int, sq (x + y) ≤ 2 * sq x + 2 * sq y := by
        intro x y; unfold sq; have h := int_sq_nonneg (x - y)
        rw [Int.add_mul, Int.mul_add, Int.mul_add]; rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at h
        have hc : y * x = x * y := Int.mul_comm _ _; omega
      unfold rowEnergy norm2 rows
      simp only [← sumInt_mul_left, ← sumInt_add]
      apply sumInt_mono; intro i; apply sumInt_mono; intro j
      have hlin : act R (C_mat p A idx i) j =
          act R (fun k => fPos (P_sub p A idx i k)) j +
          act R (fun k => C_mat p A idx i k - fPos (P_sub p A idx i k)) j := by
        unfold act; rw [← sumInt_add]; apply sumInt_congr; intro k; rw [← Int.mul_add]; congr 1; dsimp only; omega
      rw [hlin]; exact hsq2 _ _
    have hlip : rowEnergy (rows R (fun i j => fPos (P_sub p A idx i j))) ≤
        4 * rowEnergy (rows R (P_sub p A idx)) :=
      matrix_variance_fPos_le qC (by omega) (Q_of_lbl_nonneg lbl) (P_sub p A idx)
    have hcontr : rowEnergy (rows R (fun i j => C_mat p A idx i j - fPos (P_sub p A idx i j))) ≤
        sq n * rowEnergy (fun i j => C_mat p A idx i j - fPos (P_sub p A idx i j)) := by
      have hsp := rows_split (split_of_classes n Q qC.sym qC.same qC.sums)
        (fun i j => C_mat p A idx i j - fPos (P_sub p A idx i j))
      have hnn : 0 ≤ rowEnergy (rows Q (fun i j => C_mat p A idx i j - fPos (P_sub p A idx i j))) :=
        sumInt_nonneg (fun _ => norm_pos _)
      change rowEnergy (rows (complement n Q) _) ≤ _
      omega
    -- Multiply by L^2: L^136 * ||R C||^2 ≤ 8 * L^136 * ||R P||^2 + 2 * L^136 * n^2 * ||C - f(P)||^2
    -- ≤ 8 * n^2 v^2 + 2 * n^2 v^2 = 10 * n^2 v^2 ≤ L^2 * n^2 v^2.
    have h136_le_1000 : (p.L : Int) ^ 136 ≤ (p.L : Int) ^ 1000 := int_pow_mono_L p (by decide)
    have h8_136 : (p.L : Int) ^ 136 * rowEnergy (fun i j => C_mat p A idx i j - fPos (P_sub p A idx i j)) ≤
        (p.v : Int) * (p.v : Int) :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_right h136_le_1000 (sumInt_nonneg (fun _ => norm_pos _))) hEq8
    have hL2_ge10 : 10 ≤ (p.L : Int) ^ 2 := by
      have : (p.L : Int) ^ 2 = (p.L : Int) * (p.L : Int) := by simp [Int.pow_succ, int_pow_zero]
      have := Int.mul_le_mul hL hL (by omega) (by omega); omega
    have hmul : (p.L : Int) ^ 2 * ((p.L : Int) ^ 134 * rowEnergy (rows R (C_mat p A idx))) ≤
        (p.L : Int) ^ 2 * (sq n * ((p.v : Int) * (p.v : Int))) := by
      have hp : (p.L : Int) ^ 2 * (p.L : Int) ^ 134 = (p.L : Int) ^ 136 := (int_pow_add (p.L : Int) 2 134).symm
      rw [← Int.mul_assoc, hp]
      have hm1 := Int.mul_le_mul_of_nonneg_left htri (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 136)
      have hm2 := Int.mul_le_mul_of_nonneg_left hlip
        (Int.mul_nonneg (by omega : (0 : Int) ≤ 2) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 136))
      have hm3 := Int.mul_le_mul_of_nonneg_left hcontr
        (Int.mul_nonneg (by omega : (0 : Int) ≤ 2) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 136))
      have hm4 := Int.mul_le_mul_of_nonneg_left h8_136 (Int.mul_nonneg (by omega : (0 : Int) ≤ 2) (sq_pos n))
      have hm5 := Int.mul_le_mul_of_nonneg_right hL2_ge10 (Int.mul_nonneg (sq_pos n) (int_sq_nonneg (p.v : Int)))
      have hm6 := Int.mul_le_mul_of_nonneg_left hEq6 (by omega : (0 : Int) ≤ 8)
      change 8 * ((p.L : Int) ^ 136 * rowEnergy (rows R (P_sub p A idx))) ≤ 8 * (sq n * ((p.v : Int) * (p.v : Int))) at hm6
      generalize (p.L : Int) ^ 136 = L136 at hm1 hm2 hm3 hm4 hm6 hEq6 h8_136 ⊢
      rw [Int.mul_add] at hm1
      have e1 : L136 * (2 * rowEnergy (rows R (fun i j => fPos (P_sub p A idx i j)))) =
          2 * L136 * rowEnergy (rows R (fun i j => fPos (P_sub p A idx i j))) := by ac_rfl
      have e2 : 2 * L136 * (4 * rowEnergy (rows R (P_sub p A idx))) =
          8 * (L136 * rowEnergy (rows R (P_sub p A idx))) := by
        have : 2 * L136 * (4 * rowEnergy (rows R (P_sub p A idx))) =
            (2 * 4) * (L136 * rowEnergy (rows R (P_sub p A idx))) := by ac_rfl
        rw [this]; rfl
      have e3 : L136 * (2 * rowEnergy (rows R (fun i j => C_mat p A idx i j - fPos (P_sub p A idx i j)))) =
          2 * L136 * rowEnergy (rows R (fun i j => C_mat p A idx i j - fPos (P_sub p A idx i j))) := by ac_rfl
      have e4 : 2 * L136 * (sq n * rowEnergy (fun i j => C_mat p A idx i j - fPos (P_sub p A idx i j))) =
          2 * sq n * (L136 * rowEnergy (fun i j => C_mat p A idx i j - fPos (P_sub p A idx i j))) := by ac_rfl
      have e2u : 2 * sq n * ((p.v : Int) * (p.v : Int)) = 2 * (sq n * ((p.v : Int) * (p.v : Int))) := Int.mul_assoc 2 _ _
      omega
    exact Int.le_of_mul_le_mul_left hmul (int_pow_pos hLpos 2)
  -- Step 2: Loss in Eq. (10) -> L^1000 * (2 * Dstar * ||Q F||_F^2) ≤ sq n * v^2
  have hLoss : (p.L : Int) ^ 1000 * (2 * (p.Dstar : Int) * rowEnergy (cols Q (F_mat p A idx))) ≤
      sq n * ((p.v : Int) * (p.v : Int)) := by
    have hQF : rowEnergy (cols Q (F_mat p A idx)) ≤ sq n * (3 * (p.r : Int) * (p.L : Int) ^ 4 * (p.v : Int)) :=
      QF_energy_le p A hcov ht_ub idx hinj hT lbl hlbl
    have hDr24 : (p.Dstar : Int) * (p.r : Int) * (p.r : Int) ^ 24 = (p.q : Int) ^ 3 := by
      have := p.Dstar_mul_r_mul_r24
      rw [← cast_nat_pow, ← cast_nat_pow, ← Int.ofNat_mul, ← Int.ofNat_mul, this]
    have hr24 : 6 * (p.L : Int) ^ 1004 ≤ (p.r : Int) ^ 24 := by
      have h1 : 6 * (p.L : Int) ^ 1004 ≤ (p.L : Int) ^ 2000 := by
        have hp : (p.L : Int) ^ 2000 = (p.L : Int) ^ 996 * (p.L : Int) ^ 1004 := int_pow_add (p.L : Int) 996 1004
        have h6 : 6 ≤ (p.L : Int) ^ 996 := Int.le_trans (by omega : 6 ≤ (p.L : Int)) (int_le_pow_L p (by decide))
        rw [hp]; exact Int.mul_le_mul_of_nonneg_right h6 (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 1004)
      have h2 : (p.L : Int) ^ 2000 ≤ (p.r : Int) := by have := p.L2000_le_r; rw [← cast_nat_pow]; omega
      have h3 : (p.r : Int) ≤ (p.r : Int) ^ 24 := by
        have hr1 : 1 ≤ p.r := by have := p.r_ge_600; omega
        have := nat_pow_le_pow_right hr1 (m := 1) (n := 24) (by decide)
        rw [Nat.pow_one] at this; rw [← cast_nat_pow]; omega
      omega
    have hq3v : (p.q : Int) ^ 3 ≤ (p.v : Int) := by have := p.q3_le_v; rw [← cast_nat_pow]; omega
    have hDr_le : 6 * (p.L : Int) ^ 1004 * ((p.Dstar : Int) * (p.r : Int)) ≤ (p.v : Int) := by
      have hm := Int.mul_le_mul_of_nonneg_left hr24 (Int.mul_nonneg (by omega : 0 ≤ (p.Dstar : Int)) (by omega : 0 ≤ (p.r : Int)))
      rw [hDr24] at hm
      generalize (p.L : Int) ^ 1004 = L1004 at hm ⊢
      have : 6 * L1004 * ((p.Dstar : Int) * (p.r : Int)) = (p.Dstar : Int) * (p.r : Int) * (6 * L1004) := by ac_rfl
      omega
    have hm1 := Int.mul_le_mul_of_nonneg_left hQF
      (Int.mul_nonneg (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 1000)
        (Int.mul_nonneg (by omega : (0 : Int) ≤ 2) (by omega : 0 ≤ (p.Dstar : Int))))
    have hm2 := Int.mul_le_mul_of_nonneg_right hDr_le (Int.mul_nonneg (sq_pos n) (by omega : 0 ≤ (p.v : Int)))
    have hp1004 : (p.L : Int) ^ 1000 * (p.L : Int) ^ 4 = (p.L : Int) ^ 1004 := (int_pow_add (p.L : Int) 1000 4).symm
    generalize _h1000 : (p.L : Int) ^ 1000 = L1000 at hm1 hp1004 ⊢
    generalize h1004 : (p.L : Int) ^ 1004 = L1004 at hm2 hp1004
    have eR : L1000 * (2 * (p.Dstar : Int)) * (sq n * (3 * (p.r : Int) * (p.L : Int) ^ 4 * (p.v : Int))) =
        6 * (L1000 * (p.L : Int) ^ 4) * ((p.Dstar : Int) * (p.r : Int)) * (sq n * (p.v : Int)) := by
      have : L1000 * (2 * (p.Dstar : Int)) * (sq n * (3 * (p.r : Int) * (p.L : Int) ^ 4 * (p.v : Int))) =
          (2 * 3) * (L1000 * (p.L : Int) ^ 4) * ((p.Dstar : Int) * (p.r : Int)) * (sq n * (p.v : Int)) := by ac_rfl
      rw [this]; rfl
    have eL : L1000 * (2 * (p.Dstar : Int) * rowEnergy (cols Q (F_mat p A idx))) =
        L1000 * (2 * (p.Dstar : Int)) * rowEnergy (cols Q (F_mat p A idx)) := by ac_rfl
    have eV : (p.v : Int) * (sq n * (p.v : Int)) = sq n * ((p.v : Int) * (p.v : Int)) := by ac_rfl
    rw [eL]; rw [eR, hp1004] at hm1; omega
  -- Step 3: Apply DivAveraging.partition_gram.
  have hpg : sq n * total (C_mat p A idx) + rowEnergy (rows Q (B_prime p A idx)) ≤
      rowEnergy (rows R (C_mat p A idx)) + 2 * (p.Dstar : Int) * rowEnergy (cols Q (F_mat p A idx)) := by
    apply partition_gram n Q hn_sq qC.sym qC.same qC.sums (Q_of_lbl_nonneg lbl)
      (F_mat p A idx)
    · intro i bIdx; unfold F_mat A_nonlight B_arr ind
      by_cases h1 : isLeftBlk p A idx bIdx <;>
      by_cases h2 : isNonLight p A (blkCol p bIdx) (blkSym p bIdx) <;>
      by_cases h3 : A (idx i) (blkCol p bIdx) = blkSym p bIdx <;> simp [h1, h2, h3]
    · intro bIdx
      unfold d_inc F_mat
      by_cases hleft : isLeftBlk p A idx bIdx
      · have heq : sumInt t (fun i => if isLeftBlk p A idx bIdx then A_nonlight p A idx i bIdx else 0) =
            d_blk p A idx bIdx := sumInt_congr (fun i => if_pos hleft)
        rw [heq]; unfold isLeftBlk at hleft; omega
      · rw [sumInt_eq_zero (fun i => if_neg hleft)]; omega
    · funext i j; unfold B_prime J_prime; omega
    · intro i j
      unfold B_prime C_mat
      by_cases hpos : 0 < P_sub p A idx i j
      · left; rw [if_pos hpos]; omega
      · rw [if_neg hpos, Int.sub_zero]
        have hij : i ≠ j := by
          intro heq; subst heq
          have hPii : P_sub p A idx i i = 1 := by
            unfold P_sub P_arr m_arr; rw [if_pos rfl]
            have h1 : (fun c => ind (A (idx i) c = A (idx i) c)) = fun _ => 1 := funext (fun _ => by unfold ind; simp)
            rw [h1, sumInt_const, Int.mul_one]; omega
          omega
        have hne : idx i ≠ idx j := fun h => hij (hinj i j h)
        have hP_eq : P_sub p A idx i j = m_arr A (idx i) (idx j) - 1 := by
          unfold P_sub P_arr; rw [if_neg hne]; omega
        have hJ_nn : 0 ≤ J_prime p A idx i j := by
          unfold J_prime mixed F_mat A_nonlight B_arr ind
          apply sumInt_nonneg; intro bIdx
          by_cases h1 : isLeftBlk p A idx bIdx <;>
          by_cases h2 : isNonLight p A (blkCol p bIdx) (blkSym p bIdx) <;>
          by_cases h3 : A (idx i) (blkCol p bIdx) = blkSym p bIdx <;>
          by_cases h4 : A (idx j) (blkCol p bIdx) = blkSym p bIdx <;> simp [h1, h2, h3, h4]
        have hJ_le_m : J_prime p A idx i j ≤ m_arr A (idx i) (idx j) := by
          rw [m_eq_BBt A (idx i) (idx j), ← sumInt_flatten_blk p (fun c a => B_arr A (idx i) c a * B_arr A (idx j) c a)]
          unfold J_prime mixed F_mat A_nonlight B_arr ind
          apply sumInt_mono; intro bIdx
          by_cases h1 : isLeftBlk p A idx bIdx <;>
          by_cases h2 : isNonLight p A (blkCol p bIdx) (blkSym p bIdx) <;>
          by_cases h3 : A (idx i) (blkCol p bIdx) = blkSym p bIdx <;>
          by_cases h4 : A (idx j) (blkCol p bIdx) = blkSym p bIdx <;> simp [h1, h2, h3, h4]
        omega
    · intro i j; unfold C_mat
      by_cases hpos : 0 < P_sub p A idx i j
      · rw [if_pos hpos]; unfold J_prime mixed F_mat A_nonlight B_arr ind
        apply sumInt_nonneg; intro bIdx
        by_cases h1 : isLeftBlk p A idx bIdx <;>
        by_cases h2 : isNonLight p A (blkCol p bIdx) (blkSym p bIdx) <;>
        by_cases h3 : A (idx i) (blkCol p bIdx) = blkSym p bIdx <;>
        by_cases h4 : A (idx j) (blkCol p bIdx) = blkSym p bIdx <;> simp [h1, h2, h3, h4]
      · rw [if_neg hpos]; exact Int.le_refl 0
    · intro i j; unfold B_prime C_mat
      by_cases hpos : 0 < P_sub p A idx i j
      · rw [if_pos hpos, Int.sub_self, Int.zero_mul]
      · rw [if_neg hpos, Int.mul_zero]
  -- Eq. (11): L^133 * (sq n * total C + rowEnergy (rows Q B')) ≤ sq n * v^2
  have hC_nn : 0 ≤ total (C_mat p A idx) := by
    unfold total C_mat; apply sumInt_nonneg; intro i; apply sumInt_nonneg; intro j
    split
    · unfold J_prime mixed F_mat A_nonlight B_arr ind
      apply sumInt_nonneg; intro bIdx
      by_cases h1 : isLeftBlk p A idx bIdx <;>
      by_cases h2 : isNonLight p A (blkCol p bIdx) (blkSym p bIdx) <;>
      by_cases h3 : A (idx i) (blkCol p bIdx) = blkSym p bIdx <;>
      by_cases h4 : A (idx j) (blkCol p bIdx) = blkSym p bIdx <;> simp [h1, h2, h3, h4]
    · exact Int.le_refl 0
  have hQB_nn : 0 ≤ rowEnergy (rows Q (B_prime p A idx)) := sumInt_nonneg (fun _ => norm_pos _)
  have hEq11 : (p.L : Int) ^ 133 * (sq n * total (C_mat p A idx) + rowEnergy (rows Q (B_prime p A idx))) ≤
      sq n * ((p.v : Int) * (p.v : Int)) := by
    have h134_l : 2 * (p.L : Int) ^ 133 ≤ (p.L : Int) ^ 134 := by
      have hp : (p.L : Int) ^ 134 = (p.L : Int) * (p.L : Int) ^ 133 := by rw [Int.pow_succ, Int.mul_comm]
      rw [hp]; exact Int.mul_le_mul_of_nonneg_right (by omega) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 133)
    have h134_1000 : (p.L : Int) ^ 134 ≤ (p.L : Int) ^ 1000 := int_pow_mono_L p (by decide)
    have hLoss134 : (p.L : Int) ^ 134 * (2 * (p.Dstar : Int) * rowEnergy (cols Q (F_mat p A idx))) ≤
        sq n * ((p.v : Int) * (p.v : Int)) :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_right h134_1000
        (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 2) (by omega : (0 : Int) ≤ p.Dstar))
          (sumInt_nonneg (fun _ => norm_pos _)))) hLoss
    have hm := Int.mul_le_mul_of_nonneg_left hpg (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 134)
    rw [Int.mul_add, Int.mul_add] at hm
    have h2m := Int.mul_le_mul_of_nonneg_right h134_l (Int.add_nonneg (Int.mul_nonneg (sq_pos n) hC_nn) hQB_nn)
    rw [Int.mul_add ((p.L : Int) ^ 134)] at h2m
    generalize (p.L : Int) ^ 133 = L133 at h2m ⊢
    have e2 : 2 * L133 * (sq n * total (C_mat p A idx) + rowEnergy (rows Q (B_prime p A idx))) =
        2 * (L133 * (sq n * total (C_mat p A idx) + rowEnergy (rows Q (B_prime p A idx)))) := Int.mul_assoc _ _ _
    omega
  -- Split Eq. (11) into total C and rowEnergy (rows Q B')
  have hC_bd : (p.L : Int) ^ 133 * total (C_mat p A idx) ≤ (p.v : Int) * (p.v : Int) := by
    have h1 : sq n * ((p.L : Int) ^ 133 * total (C_mat p A idx)) ≤ sq n * ((p.v : Int) * (p.v : Int)) := by
      have hm := Int.mul_nonneg (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 133) hQB_nn
      rw [Int.mul_add] at hEq11
      generalize (p.L : Int) ^ 133 = L133 at hEq11 hm ⊢
      have e1 : sq n * (L133 * total (C_mat p A idx)) = L133 * (sq n * total (C_mat p A idx)) := by ac_rfl
      omega
    exact Int.le_of_mul_le_mul_left h1 hn_sq
  have hQB_bd : (p.L : Int) ^ 133 * rowEnergy (rows Q (B_prime p A idx)) ≤ sq n * ((p.v : Int) * (p.v : Int)) := by
    have hm := Int.mul_nonneg (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 133) (Int.mul_nonneg (sq_pos n) hC_nn)
    rw [Int.mul_add] at hEq11; omega
  -- Deduce Eq. (7a) and Eq. (7b)
  constructor
  · -- Eq. (7a): via DivClasses.pos_count_le
    have hpc := pos_count_le (P_sub p A idx) (C_mat p A idx) (fun i j => by
      unfold C_mat; split
      · unfold J_prime mixed F_mat A_nonlight B_arr ind
        apply sumInt_nonneg; intro bIdx
        by_cases h1 : isLeftBlk p A idx bIdx <;>
        by_cases h2 : isNonLight p A (blkCol p bIdx) (blkSym p bIdx) <;>
        by_cases h3 : A (idx i) (blkCol p bIdx) = blkSym p bIdx <;>
        by_cases h4 : A (idx j) (blkCol p bIdx) = blkSym p bIdx <;> simp [h1, h2, h3, h4]
      · exact Int.le_refl 0)
    have h130_133 : 2 * (p.L : Int) ^ 130 ≤ (p.L : Int) ^ 133 := by
      have hp : (p.L : Int) ^ 133 = (p.L : Int) ^ 3 * (p.L : Int) ^ 130 := int_pow_add (p.L : Int) 3 130
      have h2 : 2 ≤ (p.L : Int) ^ 3 := Int.le_trans (by omega : 2 ≤ (p.L : Int)) (int_le_pow_L p (by decide))
      rw [hp]; exact Int.mul_le_mul_of_nonneg_right h2 (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 130)
    have h133_1000 : (p.L : Int) ^ 133 ≤ (p.L : Int) ^ 1000 := int_pow_mono_L p (by decide)
    have h8_133 : (p.L : Int) ^ 133 * rowEnergy (fun i j => C_mat p A idx i j - fPos (P_sub p A idx i j)) ≤
        (p.v : Int) * (p.v : Int) :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_right h133_1000 (sumInt_nonneg (fun _ => norm_pos _))) hEq8
    have hcnt_nn : 0 ≤ sumInt t (fun i => sumInt t (fun j => if 0 < P_sub p A idx i j then (1 : Int) else 0)) :=
      sumInt_nonneg (fun _ => sumInt_nonneg (fun _ => by split <;> omega))
    have hm1 := Int.mul_le_mul_of_nonneg_left hpc (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 133)
    have hm2 := Int.mul_le_mul_of_nonneg_right h130_133 hcnt_nn
    rw [Int.mul_add] at hm1
    generalize (p.L : Int) ^ 130 = L130 at hm2 ⊢
    have e2 : 2 * L130 * sumInt t (fun i => sumInt t (fun j => if 0 < P_sub p A idx i j then 1 else 0)) =
        2 * (L130 * sumInt t (fun i => sumInt t (fun j => if 0 < P_sub p A idx i j then 1 else 0))) := by ac_rfl
    omega
  · -- Eq. (7b): total J' = total B' + total C, with (total B')^2 ≤ t^2 * rowEnergy (Q B') / n^2 ≤ L^-125 v^4
    have hB_le : 2 * (p.L : Int) ^ 62 * total (B_prime p A idx) ≤ (p.v : Int) * (p.v : Int) := by
      have hts := total_sq_le_rowEnergy qC (B_prime p A idx)
      have ht2 : (t : Int) * (t : Int) ≤ (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) := by
        have hm := Int.mul_le_mul ht_ub ht_ub (by omega)
          (Int.mul_nonneg (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 4) (by omega : (0 : Int) ≤ p.v))
        have hp : (p.L : Int) ^ 4 * (p.v : Int) * ((p.L : Int) ^ 4 * (p.v : Int)) =
            (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) := by
          have h8 := (int_pow_add (p.L : Int) 4 4).symm
          calc (p.L : Int) ^ 4 * (p.v : Int) * ((p.L : Int) ^ 4 * (p.v : Int))
              = ((p.L : Int) ^ 4 * (p.L : Int) ^ 4) * ((p.v : Int) * (p.v : Int)) := by ac_rfl
            _ = (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) := by rw [h8]
        omega
      have h4_le : 4 * (p.L : Int) ^ 132 ≤ (p.L : Int) ^ 133 := by
        have hp : (p.L : Int) ^ 133 = (p.L : Int) * (p.L : Int) ^ 132 := by rw [Int.pow_succ, Int.mul_comm]
        rw [hp]; exact Int.mul_le_mul_of_nonneg_right (by omega) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 132)
      have hsq_scaled : sq n * sq (2 * (p.L : Int) ^ 62 * total (B_prime p A idx)) ≤
          sq n * sq ((p.v : Int) * (p.v : Int)) := by
        have h1 := Int.mul_le_mul_of_nonneg_left hts
          (Int.mul_nonneg (by omega : (0 : Int) ≤ 4) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 124))
        have h2 := Int.mul_le_mul_of_nonneg_right ht2 hQB_nn
        have h3 := Int.mul_le_mul_of_nonneg_left h2
          (Int.mul_nonneg (by omega : (0 : Int) ≤ 4) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 124))
        have h4 := Int.mul_le_mul_of_nonneg_right h4_le (Int.mul_nonneg (int_sq_nonneg (p.v : Int)) hQB_nn)
        have h5 := Int.mul_le_mul_of_nonneg_left hQB_bd (int_sq_nonneg (p.v : Int))
        change 4 * (p.L : Int) ^ 124 * (sq n * sq (total (B_prime p A idx))) ≤
          4 * (p.L : Int) ^ 124 * ((t : Int) * (t : Int) * rowEnergy (rows Q (B_prime p A idx))) at h1
        have hp124 : (p.L : Int) ^ 62 * (p.L : Int) ^ 62 = (p.L : Int) ^ 124 := (int_pow_add (p.L : Int) 62 62).symm
        have hp132 : (p.L : Int) ^ 124 * (p.L : Int) ^ 8 = (p.L : Int) ^ 132 := (int_pow_add (p.L : Int) 124 8).symm
        generalize _h62 : (p.L : Int) ^ 62 = L62 at hp124 ⊢
        generalize _h124 : (p.L : Int) ^ 124 = L124 at h1 h3 hp124 hp132
        generalize h132 : (p.L : Int) ^ 132 = L132 at h4 hp132
        generalize h133 : (p.L : Int) ^ 133 = L133 at h4 h5
        have eL : sq n * sq (2 * L62 * total (B_prime p A idx)) =
            4 * L124 * (sq n * sq (total (B_prime p A idx))) := by
          unfold sq
          have : n * n * (2 * L62 * total (B_prime p A idx) * (2 * L62 * total (B_prime p A idx))) =
              (2 * 2) * (L62 * L62) * (n * n * (total (B_prime p A idx) * total (B_prime p A idx))) := by ac_rfl
          rw [this, hp124]; rfl
        have eM : 4 * L124 * ((p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) * rowEnergy (rows Q (B_prime p A idx))) =
            4 * (L124 * (p.L : Int) ^ 8) * (((p.v : Int) * (p.v : Int)) * rowEnergy (rows Q (B_prime p A idx))) := by ac_rfl
        have eM2 : L133 * (((p.v : Int) * (p.v : Int)) * rowEnergy (rows Q (B_prime p A idx))) =
            ((p.v : Int) * (p.v : Int)) * (L133 * rowEnergy (rows Q (B_prime p A idx))) := by ac_rfl
        have eR : ((p.v : Int) * (p.v : Int)) * (sq n * ((p.v : Int) * (p.v : Int))) =
            sq n * sq ((p.v : Int) * (p.v : Int)) := by unfold sq; ac_rfl
        rw [eL]; rw [eM, hp132] at h3; omega
      have hsq := Int.le_of_mul_le_mul_left hsq_scaled hn_sq
      exact (le_of_sq_le_sq (int_sq_nonneg (p.v : Int)) hsq).1
    have hC_62 : 2 * (p.L : Int) ^ 62 * total (C_mat p A idx) ≤ (p.v : Int) * (p.v : Int) := by
      have h2_le : 2 * (p.L : Int) ^ 62 ≤ (p.L : Int) ^ 133 := by
        have hp : (p.L : Int) ^ 133 = (p.L : Int) ^ 71 * (p.L : Int) ^ 62 := int_pow_add (p.L : Int) 71 62
        have h2 : 2 ≤ (p.L : Int) ^ 71 := Int.le_trans (by omega : 2 ≤ (p.L : Int)) (int_le_pow_L p (by decide))
        rw [hp]; exact Int.mul_le_mul_of_nonneg_right h2 (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 62)
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_right h2_le hC_nn) hC_bd
    have hsum_J : total (J_prime p A idx) = total (B_prime p A idx) + total (C_mat p A idx) := by
      unfold total B_prime
      rw [← sumInt_add]; apply sumInt_congr; intro i
      rw [← sumInt_add]; apply sumInt_congr; intro j; omega
    rw [hsum_J, Int.mul_add]
    generalize (p.L : Int) ^ 62 = L62 at hB_le hC_62 ⊢
    have eB : 2 * L62 * total (B_prime p A idx) = 2 * (L62 * total (B_prime p A idx)) := by ac_rfl
    have eC : 2 * L62 * total (C_mat p A idx) = 2 * (L62 * total (C_mat p A idx)) := by ac_rfl
    omega

end Section3

/-! ## Section 4: Signed Sums (Eq. 12), Triangles, and Final Contradiction -/

section Section4
variable (p : Params) (A : Fin p.N → Fin (p.v + 2) → Fin p.v) (hcov : IsCoveringArray A)

/-- **Eq. (12)**: For any `r ∈ G` and any subset `T ⊆ G` (possibly empty!) with `t ≤ L^4 * v`,
    `L^12 * |∑_{i : Fin t} (v * P_{r, idx i} + (P^2)_{r, idx i})| ≤ v^2`. -/
theorem eq12_signed_sum {t : Nat} (ht_ub : (t : Int) ≤ (p.L : Int) ^ 4 * (p.v : Int))
    (idx : Fin t → Fin p.N) (hinj : ∀ i j, idx i = idx j → i = j)
    (hT : ∀ i, inG p A (idx i)) (r : Fin p.N) (hr : inG p A r) :
    let S_val := sumInt t (fun i =>
      (p.v : Int) * P_arr A r (idx i) + sumInt p.N (fun u => P_arr A r u * P_arr A u (idx i)))
    (p.L : Int) ^ 12 * S_val ≤ (p.v : Int) * (p.v : Int) ∧
    (p.L : Int) ^ 12 * (-S_val) ≤ (p.v : Int) * (p.v : Int) := by
  intro S_val
  have hL : 1000 ≤ (p.L : Int) := by have := p.hL; omega
  have hLpos : (0 : Int) < p.L := by omega
  have hvpos : (0 : Int) < p.v := by have := p.v_pos; omega
  have hqpos : (0 : Int) < p.q := by have := p.q_pos; omega
  by_cases ht0 : t = 0
  · subst ht0
    have h0 : S_val = 0 := rfl
    rw [h0, Int.neg_zero, Int.mul_zero]
    exact ⟨int_sq_nonneg _, int_sq_nonneg _⟩
  · have _ht_pos : 1 ≤ t := by omega
    -- Rewrite S_val = ∑_{bIdx ∈ I_H} d_blk bIdx * y_IH bIdx + ∑_{i : Fin t} e_vec (L^22) r i
    have hPsym : ∀ x y, P_arr A x y = P_arr A y x := by
      intro x y; unfold P_arr m_arr
      have hm : sumInt (p.v + 2) (fun c => ind (A x c = A y c)) =
          sumInt (p.v + 2) (fun c => ind (A y c = A x c)) := by
        apply sumInt_congr; intro c; unfold ind
        by_cases h : A x c = A y c
        · simp [h]
        · have h' : A y c ≠ A x c := fun he => h he.symm; simp [h, h']
      have heq : (if x = y then (p.v : Int) else 0) = (if y = x then (p.v : Int) else 0) := by
        by_cases h : x = y
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (fun he => h he.symm)]
      rw [hm, heq]
    have hS_eq : S_val =
        sumInt ((p.v + 2) * p.v) (fun bIdx =>
          (if isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0) * y_IH p A ((p.L : Int) ^ 22) r bIdx) +
        sumInt ((p.v + 2) * p.v) (fun bIdx =>
          (if ¬ isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0) * y_IH p A ((p.L : Int) ^ 22) r bIdx) +
        sumInt t (e_vec p A idx ((p.L : Int) ^ 22) r) := by
      have hpt : ∀ i, (p.v : Int) * P_arr A r (idx i) + sumInt p.N (fun u => P_arr A r u * P_arr A u (idx i)) =
          product (A_IH p A idx ((p.L : Int) ^ 22)) (y_IH p A ((p.L : Int) ^ 22) r) i +
          e_vec p A idx ((p.L : Int) ^ 22) r i := by
        intro i; unfold e_vec
        have hP2 : product (P_TN p A idx) (P_arr A r) i = sumInt p.N (fun u => P_arr A r u * P_arr A u (idx i)) := by
          unfold product P_TN; apply sumInt_congr; intro u; rw [hPsym (idx i) u, Int.mul_comm]
        rw [hPsym r (idx i), hP2]; omega
      change sumInt t _ = _
      rw [sumInt_congr hpt, sumInt_add]
      congr 1
      unfold product
      rw [sumInt_swap]
      rw [← sumInt_add]
      apply sumInt_congr; intro bIdx
      rw [sumInt_mul_right, ← Int.add_mul]
      by_cases hIH : inIH p A ((p.L : Int) ^ 22) (blkCol p bIdx) (blkSym p bIdx)
      · have hA : ∀ i, A_IH p A idx ((p.L : Int) ^ 22) i bIdx = A_nonlight p A idx i bIdx := by
          intro i; unfold A_IH A_nonlight; rw [if_pos hIH, if_pos hIH.1]
        rw [sumInt_congr hA]
        change d_blk p A idx bIdx * _ = _
        by_cases hL : isLeftBlk p A idx bIdx <;> simp [hL]
      · have hy0 : y_IH p A ((p.L : Int) ^ 22) r bIdx = 0 := by unfold y_IH; rw [if_neg hIH]
        rw [hy0, Int.mul_zero, Int.mul_zero]
    -- Both left-block and removed-block sums are ≥ 0
    have hLeft_nn : 0 ≤ sumInt ((p.v + 2) * p.v) (fun bIdx =>
        (if isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0) * y_IH p A ((p.L : Int) ^ 22) r bIdx) := by
      apply sumInt_nonneg; intro bIdx
      apply Int.mul_nonneg
      · split
        · unfold d_blk d_inc A_nonlight B_arr ind; apply sumInt_nonneg; intro i
          by_cases h1 : isNonLight p A (blkCol p bIdx) (blkSym p bIdx) <;>
          by_cases h2 : A (idx i) (blkCol p bIdx) = blkSym p bIdx <;> simp [h1, h2]
        · exact Int.le_refl 0
      · unfold y_IH; split
        · exact Y_nonneg A hcov r _ _
        · exact Int.le_refl 0
    have hRem_nn : 0 ≤ sumInt ((p.v + 2) * p.v) (fun bIdx =>
        (if ¬ isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0) * y_IH p A ((p.L : Int) ^ 22) r bIdx) := by
      apply sumInt_nonneg; intro bIdx
      apply Int.mul_nonneg
      · split
        · unfold d_blk d_inc A_nonlight B_arr ind; apply sumInt_nonneg; intro i
          by_cases h1 : isNonLight p A (blkCol p bIdx) (blkSym p bIdx) <;>
          by_cases h2 : A (idx i) (blkCol p bIdx) = blkSym p bIdx <;> simp [h1, h2]
        · exact Int.le_refl 0
      · unfold y_IH; split
        · exact Y_nonneg A hcov r _ _
        · exact Int.le_refl 0
    -- Bound 1 (left blocks): 3 * L^12 * left_sum ≤ v^2 (by Cauchy + Section 3 Eq. 7b + Y_sq_cutoff H=L^22!)
    have hB1 : 3 * (p.L : Int) ^ 12 * sumInt ((p.v + 2) * p.v) (fun bIdx =>
        (if isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0) * y_IH p A ((p.L : Int) ^ 22) r bIdx) ≤
        (p.v : Int) * (p.v : Int) := by
      have hc := vec_cauchy (fun bIdx => if isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0)
        (y_IH p A ((p.L : Int) ^ 22) r)
      have hd_eq : norm2 (fun bIdx => if isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0) =
          total (J_prime p A idx) := by
        have hu2 : U2_inc (F_mat p A idx) = total (J_prime p A idx) := U2_eq_sum_j (F_mat p A idx)
        rw [← hu2]
        unfold norm2 U2_inc d_blk d_inc F_mat
        apply sumInt_congr; intro bIdx
        dsimp only; unfold sq
        by_cases hl : isLeftBlk p A idx bIdx
        · rw [if_pos hl]
          have h1 : (fun r => if isLeftBlk p A idx bIdx then A_nonlight p A idx r bIdx else 0) =
              (fun r => A_nonlight p A idx r bIdx) := funext (fun _ => if_pos hl)
          rw [h1]
        · rw [if_neg hl, sumInt_eq_zero (fun i => if_neg hl)]
      have hsec3 := (section3_bounds p A hcov ht_ub idx hinj hT).2
      have hy_bd : norm2 (y_IH p A ((p.L : Int) ^ 22) r) ≤ (p.L : Int) ^ 32 * ((p.v : Int) * (p.v : Int)) := by
        have h1 : norm2 (y_IH p A ((p.L : Int) ^ 22) r) ≤ Y_sq_cutoff p A ((p.L : Int) ^ 22 * (p.q : Int)) 1 r := by
          unfold norm2 Y_sq_cutoff
          have hfn : (fun bIdx => sq (y_IH p A ((p.L : Int) ^ 22) r bIdx)) =
              (fun bIdx => (fun c a => if inIH p A ((p.L : Int) ^ 22) c a then sq (Y_arr A r c a) else 0)
                (blkCol p bIdx) (blkSym p bIdx)) := by
            funext bIdx; unfold y_IH
            by_cases h : inIH p A ((p.L : Int) ^ 22) (blkCol p bIdx) (blkSym p bIdx) <;> simp [h, sq]
          rw [hfn, sumInt_flatten_blk p (fun c a => if inIH p A ((p.L : Int) ^ 22) c a then sq (Y_arr A r c a) else 0)]
          apply sumInt_mono; intro c; apply sumInt_mono; intro a
          unfold inIH
          by_cases h : isNonLight p A c a ∧ exc A c a ≤ (p.L : Int) ^ 22 * (p.q : Int)
          · have hle : 1 * exc A c a ≤ (p.L : Int) ^ 22 * (p.q : Int) := by rw [Int.one_mul]; exact h.2
            rw [if_pos h, if_pos hle, Int.one_mul]; exact Int.le_refl _
          · rw [if_neg h]; split
            · rw [Int.one_mul]; exact sq_pos _
            · rw [Int.zero_mul]; exact Int.le_refl 0
        exact Int.le_trans h1 hr.2.2.1
      rw [hd_eq] at hc
      have h9_le : 9 * (p.L : Int) ^ 56 ≤ (p.L : Int) ^ 62 := by
        have hp : (p.L : Int) ^ 62 = (p.L : Int) ^ 6 * (p.L : Int) ^ 56 := int_pow_add (p.L : Int) 6 56
        have h9 : 9 ≤ (p.L : Int) ^ 6 := Int.le_trans (by omega : 9 ≤ (p.L : Int)) (int_le_pow_L p (by decide))
        rw [hp]; exact Int.mul_le_mul_of_nonneg_right h9 (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 56)
      have hsq_scaled : (p.L : Int) ^ 32 * sq (3 * (p.L : Int) ^ 12 * sumInt ((p.v + 2) * p.v) (fun bIdx =>
          (if isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0) * y_IH p A ((p.L : Int) ^ 22) r bIdx)) ≤
          (p.L : Int) ^ 32 * sq ((p.v : Int) * (p.v : Int)) := by
        have hm1 := Int.mul_le_mul_of_nonneg_left hc (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 62)
        have hm2 := Int.mul_le_mul hsec3 hy_bd (norm_pos _) (int_sq_nonneg (p.v : Int))
        have hm3 := Int.mul_le_mul_of_nonneg_right h9_le
          (sq_pos (sumInt ((p.v + 2) * p.v) (fun i =>
            (if isLeftBlk p A idx i then d_blk p A idx i else 0) * y_IH p A ((p.L : Int) ^ 22) r i)))
        have hp24 : (p.L : Int) ^ 12 * (p.L : Int) ^ 12 = (p.L : Int) ^ 24 := (int_pow_add (p.L : Int) 12 12).symm
        have hp56 : (p.L : Int) ^ 32 * (p.L : Int) ^ 24 = (p.L : Int) ^ 56 := (int_pow_add (p.L : Int) 32 24).symm
        generalize _h32 : (p.L : Int) ^ 32 = L32 at hm2 hp56 ⊢
        generalize _h62 : (p.L : Int) ^ 62 = L62 at hm1 hm2 hm3 hsec3
        generalize _h56 : (p.L : Int) ^ 56 = L56 at hm3 hp56
        generalize _h24 : (p.L : Int) ^ 24 = L24 at hp24 hp56
        generalize _h12 : (p.L : Int) ^ 12 = L12 at hp24 ⊢
        generalize sumInt ((p.v + 2) * p.v) (fun bIdx =>
          (if isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0) * y_IH p A ((p.L : Int) ^ 22) r bIdx) = S_left at hm1 hm3 ⊢
        have eL : L32 * sq (3 * L12 * S_left) = 9 * (L32 * (L12 * L12)) * sq S_left := by
          unfold sq
          have : L32 * (3 * L12 * S_left * (3 * L12 * S_left)) = (3 * 3) * (L32 * (L12 * L12)) * (S_left * S_left) := by ac_rfl
          rw [this]; rfl
        have eM : L62 * (total (J_prime p A idx) * norm2 (y_IH p A ((p.L : Int) ^ 22) r)) =
            L62 * total (J_prime p A idx) * norm2 (y_IH p A ((p.L : Int) ^ 22) r) := (Int.mul_assoc _ _ _).symm
        have eR : (p.v : Int) * (p.v : Int) * (L32 * ((p.v : Int) * (p.v : Int))) =
            L32 * sq ((p.v : Int) * (p.v : Int)) := by unfold sq; ac_rfl
        rw [eL, hp24, hp56]; omega
      exact (le_of_sq_le_sq (int_sq_nonneg (p.v : Int)) (Int.le_of_mul_le_mul_left hsq_scaled (int_pow_pos hLpos 32))).1
    -- Bound 2 (removed blocks): 3 * L^12 * rem_sum ≤ v^2
    have hB2 : 3 * (p.L : Int) ^ 12 * sumInt ((p.v + 2) * p.v) (fun bIdx =>
        (if ¬ isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0) * y_IH p A ((p.L : Int) ^ 22) r bIdx) ≤
        (p.v : Int) * (p.v : Int) := by
      have hDpos : (0 : Int) < p.Dstar := by
        have := Nat.pow_pos (show 0 < p.r by have := p.r_ge_600; omega) (n := 275)
        unfold Params.Dstar; omega
      have hpt : ∀ bIdx, (p.Dstar : Int) * ((if ¬ isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0) *
          y_IH p A ((p.L : Int) ^ 22) r bIdx) ≤
          ((p.L : Int) ^ 2 * (p.q : Int) ^ 2) * sq (d_blk p A idx bIdx) := by
        intro bIdx
        have hd_nn : 0 ≤ d_blk p A idx bIdx := by
          unfold d_blk d_inc A_nonlight B_arr ind; apply sumInt_nonneg; intro i
          by_cases h1 : isNonLight p A (blkCol p bIdx) (blkSym p bIdx) <;>
          by_cases h2 : A (idx i) (blkCol p bIdx) = blkSym p bIdx <;> simp [h1, h2]
        have hy_le : 0 ≤ y_IH p A ((p.L : Int) ^ 22) r bIdx ∧
            y_IH p A ((p.L : Int) ^ 22) r bIdx ≤ (p.L : Int) ^ 2 * (p.q : Int) ^ 2 := by
          unfold y_IH; split
          · exact ⟨Y_nonneg A hcov r _ _, Int.le_trans (Y_le_h A hcov r _ _) hr.1.1⟩
          · exact ⟨Int.le_refl 0,
              Int.mul_nonneg (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 2) (int_pow_nonneg (by omega : (0 : Int) ≤ p.q) 2)⟩
        by_cases hrem : ¬ isLeftBlk p A idx bIdx
        · rw [if_pos hrem]; unfold isLeftBlk at hrem; unfold sq
          have h1 := Int.mul_le_mul_of_nonneg_right (by omega : (p.Dstar : Int) ≤ d_blk p A idx bIdx) hd_nn
          have h2 := Int.mul_le_mul h1 hy_le.2 hy_le.1 (sq_pos _)
          have eL : (p.Dstar : Int) * (d_blk p A idx bIdx * y_IH p A ((p.L : Int) ^ 22) r bIdx) =
              (p.Dstar : Int) * d_blk p A idx bIdx * y_IH p A ((p.L : Int) ^ 22) r bIdx := (Int.mul_assoc _ _ _).symm
          have eR : d_blk p A idx bIdx * d_blk p A idx bIdx * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2) =
              (p.L : Int) ^ 2 * (p.q : Int) ^ 2 * (d_blk p A idx bIdx * d_blk p A idx bIdx) := Int.mul_comm _ _
          omega
        · rw [if_neg hrem, Int.zero_mul, Int.mul_zero]
          exact Int.mul_nonneg
            (Int.mul_nonneg (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 2) (int_pow_nonneg (by omega : (0 : Int) ≤ p.q) 2))
            (sq_pos _)
      have hsum := sumInt_mono hpt
      have hu2 : sumInt ((p.v + 2) * p.v) (fun bIdx => sq (d_blk p A idx bIdx)) =
          total (mixed (A_nonlight p A idx) (A_nonlight p A idx)) := U2_eq_sum_j (A_nonlight p A idx)
      rw [sumInt_mul_left, sumInt_mul_left, hu2] at hsum
      have hj := total_jTT_le p A hcov ht_ub idx hinj hT
      have hrem_bd := Int.le_trans hsum (Int.mul_le_mul_of_nonneg_left hj
        (Int.mul_nonneg (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 2) (int_pow_nonneg (by omega : (0 : Int) ≤ p.q) 2)))
      have hr75 : 9 * (p.L : Int) ^ 22 ≤ (p.r : Int) ^ 75 := by
        have h1 : 9 * (p.L : Int) ^ 22 ≤ (p.L : Int) ^ 2000 := by
          have hp : (p.L : Int) ^ 2000 = (p.L : Int) ^ 1978 * (p.L : Int) ^ 22 := int_pow_add (p.L : Int) 1978 22
          have h9 : 9 ≤ (p.L : Int) ^ 1978 := Int.le_trans (by omega : 9 ≤ (p.L : Int)) (int_le_pow_L p (by decide))
          rw [hp]; exact Int.mul_le_mul_of_nonneg_right h9 (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 22)
        have h2 : (p.L : Int) ^ 2000 ≤ (p.r : Int) := by have := p.L2000_le_r; rw [← cast_nat_pow]; omega
        have h3 : (p.r : Int) ≤ (p.r : Int) ^ 75 := by
          have hr1 : 1 ≤ p.r := by have := p.r_ge_600; omega
          have := nat_pow_le_pow_right hr1 (m := 1) (n := 75) (by decide)
          rw [Nat.pow_one] at this; rw [← cast_nat_pow]; omega
        omega
      have hD_eq : (p.q : Int) ^ 2 * (p.r : Int) ^ 75 = (p.Dstar : Int) := by
        have := p.q2_mul_r75; rw [← cast_nat_pow, ← cast_nat_pow, ← Int.ofNat_mul, this]
      have h9D : 9 * (p.L : Int) ^ 22 * (p.q : Int) ^ 2 ≤ (p.Dstar : Int) := by
        have hm := Int.mul_le_mul_of_nonneg_left hr75 (int_pow_nonneg (by omega : (0 : Int) ≤ p.q) 2)
        rw [hD_eq] at hm
        generalize (p.L : Int) ^ 22 = L22 at hm ⊢
        have : 9 * L22 * (p.q : Int) ^ 2 = (p.q : Int) ^ 2 * (9 * L22) := by ac_rfl
        omega
      have hm1 := Int.mul_le_mul_of_nonneg_left hrem_bd
        (Int.mul_nonneg (by omega : (0 : Int) ≤ 3) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 12))
      have hm2 := Int.mul_le_mul_of_nonneg_right h9D (int_sq_nonneg (p.v : Int))
      have hp22 : (p.L : Int) ^ 12 * (p.L : Int) ^ 2 * (p.L : Int) ^ 8 = (p.L : Int) ^ 22 := by
        rw [← int_pow_add, ← int_pow_add]
      have hcancel : (p.Dstar : Int) * (3 * (p.L : Int) ^ 12 * sumInt ((p.v + 2) * p.v) (fun bIdx =>
          (if ¬ isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0) * y_IH p A ((p.L : Int) ^ 22) r bIdx)) ≤
          (p.Dstar : Int) * ((p.v : Int) * (p.v : Int)) := by
        generalize _h12 : (p.L : Int) ^ 12 = L12 at hm1 hp22 ⊢
        generalize _h22 : (p.L : Int) ^ 22 = L22 at hm1 hm2 hp22 ⊢
        have eL : (p.Dstar : Int) * (3 * L12 * sumInt ((p.v + 2) * p.v) (fun bIdx =>
            (if ¬ isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0) * y_IH p A L22 r bIdx)) =
            3 * L12 * ((p.Dstar : Int) * sumInt ((p.v + 2) * p.v) (fun bIdx =>
            (if ¬ isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0) * y_IH p A L22 r bIdx)) := by
          rw [← Int.mul_assoc, Int.mul_comm (p.Dstar : Int) (3 * L12), Int.mul_assoc]
        have eR : 3 * L12 * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2 * (3 * (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)))) =
            9 * (L12 * (p.L : Int) ^ 2 * (p.L : Int) ^ 8) * (p.q : Int) ^ 2 * ((p.v : Int) * (p.v : Int)) := by
          have : 3 * L12 * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2 * (3 * (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)))) =
              (3 * 3) * (L12 * (p.L : Int) ^ 2 * (p.L : Int) ^ 8) * (p.q : Int) ^ 2 * ((p.v : Int) * (p.v : Int)) := by ac_rfl
          rw [this]; rfl
        rw [eL]; rw [eR, hp22] at hm1; omega
      exact Int.le_of_mul_le_mul_left hcancel hDpos
    -- Bound 3 (error sum): 3 * L^12 * |∑ e_vec (L^22) r| ≤ v^2 (by cauchy_int + eq5_err_H22!)
    have hB3 : 3 * (p.L : Int) ^ 12 * sumInt t (e_vec p A idx ((p.L : Int) ^ 22) r) ≤ (p.v : Int) * (p.v : Int) ∧
        3 * (p.L : Int) ^ 12 * (-sumInt t (e_vec p A idx ((p.L : Int) ^ 22) r)) ≤ (p.v : Int) * (p.v : Int) := by
      have hc := cauchy_int t (e_vec p A idx ((p.L : Int) ^ 22) r)
      have herr := eq5_err_H22 p A hcov ht_ub idx hinj hT r hr
      have h36 : 36 ≤ (p.L : Int) ^ 4 := Int.le_trans (by omega : 36 ≤ (p.L : Int)) (int_le_pow_L p (by decide))
      have hsq_scaled : (p.L : Int) ^ 4 * sq (3 * (p.L : Int) ^ 12 * sumInt t (e_vec p A idx ((p.L : Int) ^ 22) r)) ≤
          (p.L : Int) ^ 4 * sq ((p.v : Int) * (p.v : Int)) := by
        change sumInt t (e_vec p A idx ((p.L : Int) ^ 22) r) * sumInt t (e_vec p A idx ((p.L : Int) ^ 22) r) ≤
          (t : Int) * norm2 (e_vec p A idx ((p.L : Int) ^ 22) r) at hc
        have hm1 := Int.mul_le_mul_of_nonneg_left hc
          (Int.mul_nonneg (by omega : (0 : Int) ≤ 9) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 28))
        have hm2 := Int.mul_le_mul_of_nonneg_right ht_ub (norm_pos (e_vec p A idx ((p.L : Int) ^ 22) r))
        have hm3 := Int.mul_le_mul_of_nonneg_left hm2
          (Int.mul_nonneg (by omega : (0 : Int) ≤ 9) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 28))
        have hm4 := Int.mul_le_mul_of_nonneg_left herr (Int.mul_nonneg (by omega : (0 : Int) ≤ 9) (by omega : 0 ≤ (p.v : Int)))
        have hm5 := Int.mul_le_mul_of_nonneg_right h36 (sq_pos ((p.v : Int) * (p.v : Int)))
        have hp28 : (p.L : Int) ^ 4 * ((p.L : Int) ^ 12 * (p.L : Int) ^ 12) = (p.L : Int) ^ 28 := by
          rw [← int_pow_add, ← int_pow_add]
        have hp32 : (p.L : Int) ^ 28 * (p.L : Int) ^ 4 = (p.L : Int) ^ 32 := (int_pow_add (p.L : Int) 28 4).symm
        generalize _h12 : (p.L : Int) ^ 12 = L12 at hp28 ⊢
        generalize _h28 : (p.L : Int) ^ 28 = L28 at hm1 hm3 hp28 hp32
        generalize _h32 : (p.L : Int) ^ 32 = L32 at hm4 hp32
        generalize sumInt t (e_vec p A idx ((p.L : Int) ^ 22) r) = Se at hm1 ⊢
        generalize norm2 (e_vec p A idx ((p.L : Int) ^ 22) r) = Ne at hm1 hm3 hm4
        have eL : (p.L : Int) ^ 4 * sq (3 * L12 * Se) = 9 * ((p.L : Int) ^ 4 * (L12 * L12)) * (Se * Se) := by
          unfold sq
          have : (p.L : Int) ^ 4 * (3 * L12 * Se * (3 * L12 * Se)) =
              (3 * 3) * ((p.L : Int) ^ 4 * (L12 * L12)) * (Se * Se) := by ac_rfl
          rw [this]; rfl
        have eM : 9 * L28 * ((p.L : Int) ^ 4 * (p.v : Int) * Ne) =
            9 * (p.v : Int) * ((L28 * (p.L : Int) ^ 4) * Ne) := by ac_rfl
        have eR : 9 * (p.v : Int) * (4 * ((p.v : Int) * (p.v : Int) * (p.v : Int))) =
            36 * sq ((p.v : Int) * (p.v : Int)) := by
          unfold sq
          have : 9 * (p.v : Int) * (4 * ((p.v : Int) * (p.v : Int) * (p.v : Int))) =
              (9 * 4) * ((p.v : Int) * (p.v : Int) * ((p.v : Int) * (p.v : Int))) := by ac_rfl
          rw [this]; rfl
        rw [eL, hp28]; rw [eM, hp32] at hm3; omega
      have ⟨hpos_b, hneg_b⟩ := le_of_sq_le_sq (int_sq_nonneg (p.v : Int))
        (Int.le_of_mul_le_mul_left hsq_scaled (int_pow_pos hLpos 4))
      have hneg_eq : 3 * (p.L : Int) ^ 12 * (-sumInt t (e_vec p A idx ((p.L : Int) ^ 22) r)) =
          -(3 * (p.L : Int) ^ 12 * sumInt t (e_vec p A idx ((p.L : Int) ^ 22) r)) := Int.mul_neg _ _
      exact ⟨hpos_b, by rw [hneg_eq]; exact hneg_b⟩
    -- Combine B1, B2, B3.
    rw [hS_eq]
    have hL12_nn : 0 ≤ (p.L : Int) ^ 12 := int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 12
    have h1 := Int.mul_nonneg hL12_nn hLeft_nn
    have h2 := Int.mul_nonneg hL12_nn hRem_nn
    have hv2_nn : 0 ≤ (p.v : Int) * (p.v : Int) := int_sq_nonneg (p.v : Int)
    constructor
    · rw [Int.mul_add, Int.mul_add]
      have : 3 * (p.L : Int) ^ 12 * (sumInt ((p.v + 2) * p.v) (fun bIdx =>
          (if isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0) * y_IH p A ((p.L : Int) ^ 22) r bIdx)) =
          3 * ((p.L : Int) ^ 12 * sumInt ((p.v + 2) * p.v) (fun bIdx =>
          (if isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0) * y_IH p A ((p.L : Int) ^ 22) r bIdx)) :=
        Int.mul_assoc 3 _ _
      have : 3 * (p.L : Int) ^ 12 * (sumInt ((p.v + 2) * p.v) (fun bIdx =>
          (if ¬ isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0) * y_IH p A ((p.L : Int) ^ 22) r bIdx)) =
          3 * ((p.L : Int) ^ 12 * sumInt ((p.v + 2) * p.v) (fun bIdx =>
          (if ¬ isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0) * y_IH p A ((p.L : Int) ^ 22) r bIdx)) :=
        Int.mul_assoc 3 _ _
      have : 3 * (p.L : Int) ^ 12 * sumInt t (e_vec p A idx ((p.L : Int) ^ 22) r) =
          3 * ((p.L : Int) ^ 12 * sumInt t (e_vec p A idx ((p.L : Int) ^ 22) r)) :=
        Int.mul_assoc 3 _ _
      omega
    · have hneg : (p.L : Int) ^ 12 * (-(sumInt ((p.v + 2) * p.v) (fun bIdx =>
          (if isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0) * y_IH p A ((p.L : Int) ^ 22) r bIdx) +
          sumInt ((p.v + 2) * p.v) (fun bIdx =>
          (if ¬ isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0) * y_IH p A ((p.L : Int) ^ 22) r bIdx) +
          sumInt t (e_vec p A idx ((p.L : Int) ^ 22) r))) =
          -((p.L : Int) ^ 12 * sumInt ((p.v + 2) * p.v) (fun bIdx =>
            (if isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0) * y_IH p A ((p.L : Int) ^ 22) r bIdx)) -
          ((p.L : Int) ^ 12 * sumInt ((p.v + 2) * p.v) (fun bIdx =>
            (if ¬ isLeftBlk p A idx bIdx then d_blk p A idx bIdx else 0) * y_IH p A ((p.L : Int) ^ 22) r bIdx)) +
          (p.L : Int) ^ 12 * (-sumInt t (e_vec p A idx ((p.L : Int) ^ 22) r)) := by
        rw [Int.mul_neg, Int.mul_add, Int.mul_add, Int.mul_neg]; omega
      rw [hneg]
      have : 3 * (p.L : Int) ^ 12 * (-sumInt t (e_vec p A idx ((p.L : Int) ^ 22) r)) =
          3 * ((p.L : Int) ^ 12 * (-sumInt t (e_vec p A idx ((p.L : Int) ^ 22) r))) :=
        Int.mul_assoc 3 _ _
      omega

/-- Core contradiction under `Params`: `False`! -/
theorem contradiction_of_params : False := by
  have hL : 1000 ≤ (p.L : Int) := by have := p.hL; omega
  have hLpos : (0 : Int) < p.L := by omega
  have hvpos : (0 : Int) < p.v := by have := p.v_pos; omega
  have hNpos : (0 : Int) < p.N := by have := p.N_pos; omega
  have hqpos : (0 : Int) < p.q := by have := p.q_pos; omega
  let W : Mat p.N := fun r s => if G_ind p A r = 1 ∧ G_ind p A s = 1 ∧ 0 < P_arr A r s then 1 else 0
  let Z : Mat p.N := fun r s => if G_ind p A r = 1 ∧ G_ind p A s = 1 ∧ P_arr A r s < 0 then 1 else 0
  let U : Mat p.N := fun r s => if G_ind p A r = 1 ∧ G_ind p A s = 1 ∧ P_arr A r s ≠ 0 then 1 else 0
  have hG_iff : ∀ r, G_ind p A r = 1 ↔ inG p A r := by
    intro r; unfold G_ind; split <;> simp_all
  -- Size bound: for any r ∈ G, |S_r ∪ Z_r| ≤ L^4 * v (hence |S_r| ≤ L^4 * v too!)
  have hU_sz : ∀ r, inG p A r → sumInt p.N (fun s => if inG p A s ∧ P_arr A r s ≠ 0 then (1 : Int) else 0) ≤
      (p.L : Int) ^ 4 * (p.v : Int) := by
    intro r hr
    have hpt : ∀ s, (if inG p A s ∧ P_arr A r s ≠ 0 then (1 : Int) else 0) ≤ sq (P_arr A r s) := by
      intro s; by_cases h : inG p A s ∧ P_arr A r s ≠ 0
      · rw [if_pos h]; have ⟨h1, h2⟩ := int_abs_le_sq (P_arr A r s); unfold sq; omega
      · rw [if_neg h]; exact sq_pos _
    exact Int.le_trans (sumInt_mono hpt) (P_norm2_on_G0 p A hcov r hr.1)
  have hS_sz : ∀ r, inG p A r → sumInt p.N (fun s => if inG p A s ∧ 0 < P_arr A r s then (1 : Int) else 0) ≤
      (p.L : Int) ^ 4 * (p.v : Int) := by
    intro r hr
    have hpt : ∀ s, (if inG p A s ∧ 0 < P_arr A r s then (1 : Int) else 0) ≤
        (if inG p A s ∧ P_arr A r s ≠ 0 then 1 else 0) := by
      intro s; by_cases h : inG p A s ∧ 0 < P_arr A r s
      · rw [if_pos h, if_pos ⟨h.1, by omega⟩]; exact Int.le_refl 1
      · rw [if_neg h]; split <;> omega
    exact Int.le_trans (sumInt_mono hpt) (hU_sz r hr)
  -- Step 1: Triangle bound L^130 * tri ≤ N * v^2 (via DivClasses.triangle_reindex_le + Section 3 Eq. 7a!)
  let tri := sumInt p.N (fun r => sumInt p.N (fun s => sumInt p.N (fun u => W r s * W r u * Z s u)))
  have htri : (p.L : Int) ^ 130 * tri ≤ (p.N : Int) * ((p.v : Int) * (p.v : Int)) := by
    have hre := triangle_reindex_le A (G_ind p A)
    have hrow : ∀ s : Fin p.N, (p.L : Int) ^ 130 * sumInt p.N (fun r => sumInt p.N (fun u => U s r * U s u * W r u)) ≤
        (p.v : Int) * (p.v : Int) := by
      intro s
      by_cases hs : inG p A s
      · rcases exists_subset_idx (fun r : Fin p.N => inG p A r ∧ P_arr A s r ≠ 0) with ⟨tu, uidx, huinj, humem, _, husum⟩
        have htu_ub : (tu : Int) ≤ (p.L : Int) ^ 4 * (p.v : Int) := by
          have h1 := husum (fun _ => (1 : Int))
          rw [sumInt_const, Int.mul_one] at h1; rw [h1]; exact hU_sz s hs
        have heq_pos : sumInt p.N (fun r => sumInt p.N (fun u => U s r * U s u * W r u)) =
            sumInt tu (fun i => sumInt tu (fun j => if 0 < P_sub p A uidx i j then 1 else 0)) := by
          unfold P_sub
          rw [sumInt_congr (fun i => husum (fun u => if 0 < P_arr A (uidx i) u then 1 else 0))]
          rw [husum (fun r => sumInt p.N (fun u => if inG p A u ∧ P_arr A s u ≠ 0 then (if 0 < P_arr A r u then 1 else 0) else 0))]
          apply sumInt_congr; intro r
          by_cases hsr_ok : inG p A r ∧ P_arr A s r ≠ 0
          · rw [if_pos hsr_ok]
            apply sumInt_congr; intro u
            have hs1 : G_ind p A s = 1 := (hG_iff s).mpr hs
            have hr1 : G_ind p A r = 1 := (hG_iff r).mpr hsr_ok.1
            change (if G_ind p A s = 1 ∧ G_ind p A r = 1 ∧ P_arr A s r ≠ 0 then (1 : Int) else 0) *
              (if G_ind p A s = 1 ∧ G_ind p A u = 1 ∧ P_arr A s u ≠ 0 then 1 else 0) *
              (if G_ind p A r = 1 ∧ G_ind p A u = 1 ∧ 0 < P_arr A r u then 1 else 0) = _
            by_cases hu : inG p A u <;> by_cases hsu : P_arr A s u ≠ 0 <;> by_cases hru : 0 < P_arr A r u <;>
              simp [hs, hs1, hsr_ok.1, hsr_ok.2, hr1, hu, hsu, hru, G_ind]
          · rw [if_neg hsr_ok]
            apply sumInt_eq_zero; intro u
            change (if G_ind p A s = 1 ∧ G_ind p A r = 1 ∧ P_arr A s r ≠ 0 then (1 : Int) else 0) * _ * _ = 0
            have hne : ¬ (G_ind p A s = 1 ∧ G_ind p A r = 1 ∧ P_arr A s r ≠ 0) := fun h =>
              hsr_ok ⟨(hG_iff r).mp h.2.1, h.2.2⟩
            rw [if_neg hne]; simp
        rw [heq_pos]
        exact (section3_bounds p A hcov htu_ub uidx huinj (fun i => (humem i).1)).1
      · have hs0 : G_ind p A s ≠ 1 := fun h => hs ((hG_iff s).mp h)
        have h0 : sumInt p.N (fun r => sumInt p.N (fun u => U s r * U s u * W r u)) = 0 :=
          sumInt_eq_zero (fun r => sumInt_eq_zero (fun u => by
            change (if G_ind p A s = 1 ∧ _ then (1 : Int) else 0) * _ * _ = 0
            rw [if_neg (fun h => hs0 h.1)]; simp))
        rw [h0, Int.mul_zero]; exact int_sq_nonneg _
    have hsum := sumInt_mono hrow
    rw [sumInt_mul_left, sumInt_const] at hsum
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hre (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 130)) hsum
  -- Step 2: Energy bound L^8 * energyV ≤ 2 * N * v^3, and Outer error L^12 * outerV ≤ N * v^2
  let massV := mass (P_arr A) W
  let outerV := outerError (P_arr A) W (p.v : Int)
  let energyV := energy (P_arr A) W
  let budgetV := budget (P_arr A) W
  -- Bound outerV: for each r ∈ G, R_err r r ≤ v^2 / L^12 (by eq12 on T = S_r!)
  have houter : (p.L : Int) ^ 12 * outerV ≤ (p.N : Int) * ((p.v : Int) * (p.v : Int)) := by
    have hrow : ∀ r : Fin p.N, (p.L : Int) ^ 12 * DivCounting.R (P_arr A) W (p.v : Int) r r ≤ (p.v : Int) * (p.v : Int) := by
      intro r
      by_cases hr : inG p A r
      · rcases exists_subset_idx (fun s : Fin p.N => inG p A s ∧ 0 < P_arr A r s) with ⟨ts, sidx, hsinj, hsmem, _, hssum⟩
        have hts_ub : (ts : Int) ≤ (p.L : Int) ^ 4 * (p.v : Int) := by
          have h1 := hssum (fun _ => (1 : Int))
          rw [sumInt_const, Int.mul_one] at h1; rw [h1]; exact hS_sz r hr
        have hReq : DivCounting.R (P_arr A) W (p.v : Int) r r =
            sumInt ts (fun i => (p.v : Int) * P_arr A r (sidx i) + sumInt p.N (fun u => P_arr A r u * P_arr A u (sidx i))) := by
          unfold DivCounting.R
          rw [hssum (fun u => (p.v : Int) * P_arr A r u + sumInt p.N (fun i => P_arr A r i * P_arr A i u))]
          apply sumInt_congr; intro u
          have hr1 : G_ind p A r = 1 := (hG_iff r).mpr hr
          have hPsym : ∀ x y, P_arr A x y = P_arr A y x := by
            intro x y; unfold P_arr m_arr
            have hm : sumInt (p.v + 2) (fun c => ind (A x c = A y c)) =
                sumInt (p.v + 2) (fun c => ind (A y c = A x c)) := by
              apply sumInt_congr; intro c; unfold ind
              by_cases h : A x c = A y c
              · simp [h]
              · have h' : A y c ≠ A x c := fun he => h he.symm; simp [h, h']
            have heq : (if x = y then (p.v : Int) else 0) = (if y = x then (p.v : Int) else 0) := by
              by_cases h : x = y
              · rw [if_pos h, if_pos h.symm]
              · rw [if_neg h, if_neg (fun he => h he.symm)]
            rw [hm, heq]
          have hP2eq : sumInt p.N (fun i => P_arr A r i * P_arr A u i) =
              sumInt p.N (fun i => P_arr A r i * P_arr A i u) :=
            sumInt_congr (fun i => by rw [hPsym u i])
          rw [hP2eq]
          change (if G_ind p A r = 1 ∧ G_ind p A u = 1 ∧ 0 < P_arr A r u then (1 : Int) else 0) * _ = _
          by_cases hu : inG p A u <;> by_cases hp : 0 < P_arr A r u <;>
            simp [hr, hr1, hu, hp, G_ind]
        rw [hReq]
        exact (eq12_signed_sum p A hcov hts_ub sidx hsinj (fun i => (hsmem i).1) r hr).1
      · have hr0 : G_ind p A r ≠ 1 := fun h => hr ((hG_iff r).mp h)
        have h0 : DivCounting.R (P_arr A) W (p.v : Int) r r = 0 := by
          unfold DivCounting.R; apply sumInt_eq_zero; intro u
          change (if G_ind p A r = 1 ∧ _ then (1 : Int) else 0) * _ = 0
          rw [if_neg (fun h => hr0 h.1), Int.zero_mul]
        rw [h0, Int.mul_zero]; exact int_sq_nonneg _
    have hs := sumInt_mono hrow
    rw [sumInt_mul_left, sumInt_const] at hs; exact hs
  -- Bound innerV = ∑_{r, s} W r s * R(r, s) ≤ L^4 * L^-12 * N * v^3 = L^-8 * N * v^3
  have hinner : (p.L : Int) ^ 8 * inner (P_arr A) W (p.v : Int) ≤ (p.N : Int) * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by
    have hrow : ∀ r : Fin p.N, (p.L : Int) ^ 8 * sumInt p.N (fun s => W r s * DivCounting.R (P_arr A) W (p.v : Int) r s) ≤
        (p.v : Int) * (p.v : Int) * (p.v : Int) := by
      intro r
      by_cases hr : inG p A r
      · rcases exists_subset_idx (fun u : Fin p.N => inG p A u ∧ 0 < P_arr A r u) with ⟨ts, sidx, hsinj, hsmem, _, hssum⟩
        have hts_ub : (ts : Int) ≤ (p.L : Int) ^ 4 * (p.v : Int) := by
          have h1 := hssum (fun _ => (1 : Int))
          rw [sumInt_const, Int.mul_one] at h1; rw [h1]; exact hS_sz r hr
        have hpt : ∀ s : Fin p.N, (p.L : Int) ^ 12 * (W r s * DivCounting.R (P_arr A) W (p.v : Int) r s) ≤
            W r s * ((p.v : Int) * (p.v : Int)) := by
          intro s
          by_cases hW : W r s = 1
          · rw [hW, Int.one_mul, Int.one_mul]
            have hs : inG p A s := by
              change (if G_ind p A r = 1 ∧ G_ind p A s = 1 ∧ 0 < P_arr A r s then (1 : Int) else 0) = 1 at hW
              by_cases h : G_ind p A r = 1 ∧ G_ind p A s = 1 ∧ 0 < P_arr A r s
              · exact (hG_iff s).mp h.2.1
              · simp [h] at hW
            have hReq : DivCounting.R (P_arr A) W (p.v : Int) r s =
                sumInt ts (fun i => (p.v : Int) * P_arr A s (sidx i) + sumInt p.N (fun w => P_arr A s w * P_arr A w (sidx i))) := by
              unfold DivCounting.R
              rw [hssum (fun u => (p.v : Int) * P_arr A s u + sumInt p.N (fun w => P_arr A s w * P_arr A w u))]
              apply sumInt_congr; intro u
              have hr1 : G_ind p A r = 1 := (hG_iff r).mpr hr
              have hPsym : ∀ x y, P_arr A x y = P_arr A y x := by
                intro x y; unfold P_arr m_arr
                have hm : sumInt (p.v + 2) (fun c => ind (A x c = A y c)) =
                    sumInt (p.v + 2) (fun c => ind (A y c = A x c)) := by
                  apply sumInt_congr; intro c; unfold ind
                  by_cases h : A x c = A y c
                  · simp [h]
                  · have h' : A y c ≠ A x c := fun he => h he.symm; simp [h, h']
                have heq : (if x = y then (p.v : Int) else 0) = (if y = x then (p.v : Int) else 0) := by
                  by_cases h : x = y
                  · rw [if_pos h, if_pos h.symm]
                  · rw [if_neg h, if_neg (fun he => h he.symm)]
                rw [hm, heq]
              have hP2eq : sumInt p.N (fun i => P_arr A s i * P_arr A u i) =
                  sumInt p.N (fun i => P_arr A s i * P_arr A i u) :=
                sumInt_congr (fun i => by rw [hPsym u i])
              rw [hP2eq]
              change (if G_ind p A r = 1 ∧ G_ind p A u = 1 ∧ 0 < P_arr A r u then (1 : Int) else 0) * _ = _
              by_cases hu : inG p A u <;> by_cases hp : 0 < P_arr A r u <;> simp [hr, hr1, hu, hp, G_ind]
            rw [hReq]
            exact (eq12_signed_sum p A hcov hts_ub sidx hsinj (fun i => (hsmem i).1) s hs).1
          · have hW0 : W r s = 0 := by
              change (if G_ind p A r = 1 ∧ G_ind p A s = 1 ∧ 0 < P_arr A r s then (1 : Int) else 0) ≠ 1 at hW
              change (if G_ind p A r = 1 ∧ G_ind p A s = 1 ∧ 0 < P_arr A r s then (1 : Int) else 0) = 0
              split at hW <;> simp_all
            rw [hW0, Int.zero_mul, Int.mul_zero, Int.zero_mul]; exact Int.le_refl 0
        have hs := sumInt_mono hpt
        rw [sumInt_mul_left, sumInt_mul_right] at hs
        have hWsum : sumInt p.N (fun s => W r s) ≤ (p.L : Int) ^ 4 * (p.v : Int) := by
          have heq : sumInt p.N (fun s => W r s) = sumInt p.N (fun s => if inG p A s ∧ 0 < P_arr A r s then 1 else 0) := by
            apply sumInt_congr; intro s; have hr1 := (hG_iff r).mpr hr
            change (if G_ind p A r = 1 ∧ G_ind p A s = 1 ∧ 0 < P_arr A r s then (1 : Int) else 0) = _
            by_cases hu : inG p A s <;> by_cases hp : 0 < P_arr A r s <;> simp [hr, hr1, hu, hp, G_ind]
          rw [heq]; exact hS_sz r hr
        have hmul := Int.le_trans hs (Int.mul_le_mul_of_nonneg_right hWsum (int_sq_nonneg (p.v : Int)))
        have hp12 : (p.L : Int) ^ 4 * (p.L : Int) ^ 8 = (p.L : Int) ^ 12 := (int_pow_add (p.L : Int) 4 8).symm
        have hcancel : (p.L : Int) ^ 4 * ((p.L : Int) ^ 8 * sumInt p.N (fun s => W r s * DivCounting.R (P_arr A) W (p.v : Int) r s)) ≤
            (p.L : Int) ^ 4 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by
          rw [← Int.mul_assoc, hp12]
          have eR : (p.L : Int) ^ 4 * (p.v : Int) * ((p.v : Int) * (p.v : Int)) =
              (p.L : Int) ^ 4 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by ac_rfl
          omega
        exact Int.le_of_mul_le_mul_left hcancel (int_pow_pos hLpos 4)
      · have hr0 : G_ind p A r ≠ 1 := fun h => hr ((hG_iff r).mp h)
        have h0 : sumInt p.N (fun s => W r s * DivCounting.R (P_arr A) W (p.v : Int) r s) = 0 :=
          sumInt_eq_zero (fun s => by
            change (if G_ind p A r = 1 ∧ _ then (1 : Int) else 0) * _ = 0
            rw [if_neg (fun h => hr0 h.1), Int.zero_mul])
        rw [h0, Int.mul_zero]
        exact Int.mul_nonneg (int_sq_nonneg (p.v : Int)) (by omega)
    have hs := sumInt_mono hrow
    rw [sumInt_mul_left, sumInt_const] at hs; exact hs
  -- Energy bound via DivCounting.energy_le.
  have hWsym : ∀ r s, W r s = W s r := by
    intro r s
    have hPsym : P_arr A r s = P_arr A s r := by
      unfold P_arr m_arr
      have hm : sumInt (p.v + 2) (fun c => ind (A r c = A s c)) =
          sumInt (p.v + 2) (fun c => ind (A s c = A r c)) := by
        apply sumInt_congr; intro c; unfold ind
        by_cases h : A r c = A s c
        · simp [h]
        · have h' : A s c ≠ A r c := fun he => h he.symm; simp [h, h']
      have heq : (if r = s then (p.v : Int) else 0) = (if s = r then (p.v : Int) else 0) := by
        by_cases h : r = s
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (fun he => h he.symm)]
      rw [hm, heq]
    change (if G_ind p A r = 1 ∧ G_ind p A s = 1 ∧ 0 < P_arr A r s then (1 : Int) else 0) =
      (if G_ind p A s = 1 ∧ G_ind p A r = 1 ∧ 0 < P_arr A s r then 1 else 0)
    rw [hPsym]
    by_cases h1 : G_ind p A r = 1 <;> by_cases h2 : G_ind p A s = 1 <;> by_cases h3 : 0 < P_arr A s r <;> simp [h1, h2, h3]
  have hsign : ∀ r s u, 0 ≤ W r s * W r u * P_arr A s u + W r s * W r u * Z s u := by
    intro r s u
    by_cases h1 : W r s = 1 ∧ W r u = 1
    · rw [h1.1, h1.2, Int.one_mul, Int.one_mul, Int.one_mul]
      have hs1 : G_ind p A s = 1 := by
        have hw := h1.1; change (if G_ind p A r = 1 ∧ G_ind p A s = 1 ∧ 0 < P_arr A r s then (1 : Int) else 0) = 1 at hw
        by_cases h : G_ind p A r = 1 ∧ G_ind p A s = 1 ∧ 0 < P_arr A r s
        · exact h.2.1
        · simp [h] at hw
      have hu1 : G_ind p A u = 1 := by
        have hw := h1.2; change (if G_ind p A r = 1 ∧ G_ind p A u = 1 ∧ 0 < P_arr A r u then (1 : Int) else 0) = 1 at hw
        by_cases h : G_ind p A r = 1 ∧ G_ind p A u = 1 ∧ 0 < P_arr A r u
        · exact h.2.1
        · simp [h] at hw
      have hP_ge : -1 ≤ P_arr A s u := by
        unfold P_arr m_arr
        by_cases hsu : s = u
        · subst hsu; rw [if_pos rfl]
          have h1 : (fun c => ind (A s c = A s c)) = fun _ => 1 := funext (fun _ => by unfold ind; simp)
          rw [h1, sumInt_const, Int.mul_one]; omega
        · rw [if_neg hsu, Int.sub_zero]
          have : 0 ≤ sumInt (p.v + 2) (fun c => ind (A s c = A u c)) :=
            sumInt_nonneg (fun _ => by unfold ind; split <;> omega)
          omega
      change 0 ≤ P_arr A s u + (if G_ind p A s = 1 ∧ G_ind p A u = 1 ∧ P_arr A s u < 0 then 1 else 0)
      by_cases hneg : P_arr A s u < 0
      · rw [if_pos ⟨hs1, hu1, hneg⟩]; omega
      · rw [if_neg (fun h => hneg h.2.2)]; omega
    · have h0 : W r s * W r u = 0 := by
        have h01 : ∀ a b, W a b = 0 ∨ W a b = 1 := fun a b => by
          dsimp only [W]; split <;> simp
        rcases h01 r s with hs | hs <;> rcases h01 r u with hu | hu
        · rw [hs, Int.zero_mul]
        · rw [hs, Int.zero_mul]
        · rw [hu, Int.mul_zero]
        · exact False.elim (h1 ⟨hs, hu⟩)
      rw [h0, Int.zero_mul, Int.zero_mul]; decide
  have hen_le := energy_le (P_arr A) W Z (p.v : Int) (by omega) hWsym hsign
  have htri_eq : triangles W Z = tri := by
    unfold triangles; rw [sumInt_swap]
    apply sumInt_congr; intro r; apply sumInt_congr; intro s; rw [hWsym s r]
  rw [htri_eq] at hen_le
  have henergy : (p.L : Int) ^ 8 * energyV ≤ 2 * (p.N : Int) * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by
    have h8_130 : (p.L : Int) ^ 8 ≤ (p.L : Int) ^ 130 := int_pow_mono_L p (by decide)
    have htri_nn : 0 ≤ tri := sumInt_nonneg (fun _ => sumInt_nonneg (fun _ => sumInt_nonneg (fun _ =>
      Int.mul_nonneg (Int.mul_nonneg (by dsimp only [W]; split <;> omega)
        (by dsimp only [W]; split <;> omega))
        (by dsimp only [Z]; split <;> omega))))
    have htri8 : (p.L : Int) ^ 8 * ((p.v : Int) * tri) ≤ (p.N : Int) * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by
      have hm := Int.mul_le_mul_of_nonneg_left (Int.le_trans (Int.mul_le_mul_of_nonneg_right h8_130 htri_nn) htri) (by omega : 0 ≤ (p.v : Int))
      have eL : (p.L : Int) ^ 8 * ((p.v : Int) * tri) = (p.v : Int) * ((p.L : Int) ^ 8 * tri) := by ac_rfl
      have eR : (p.v : Int) * ((p.N : Int) * ((p.v : Int) * (p.v : Int))) = (p.N : Int) * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by ac_rfl
      omega
    have hm := Int.mul_le_mul_of_nonneg_left hen_le (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 8)
    rw [Int.mul_add] at hm
    have e2 : 2 * (p.N : Int) * ((p.v : Int) * (p.v : Int) * (p.v : Int)) =
        (p.N : Int) * ((p.v : Int) * (p.v : Int) * (p.v : Int)) +
        (p.N : Int) * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by
      have : (2 : Int) = 1 + 1 := rfl; rw [this, Int.add_mul, Int.one_mul, Int.add_mul]
    change (p.L : Int) ^ 8 * energy (P_arr A) W ≤ _
    omega
  -- Step 3: Budget bound budgetV ≤ L^4 * N * v and Cauchy (v * massV - outerV)^2 ≤ budgetV * energyV
  have hbudget : budgetV ≤ (p.L : Int) ^ 4 * (p.N : Int) * (p.v : Int) := by
    have hrow : ∀ r : Fin p.N, sumInt p.N (fun i => active (P_arr A) W r i * active (P_arr A) W r i) ≤
        (p.L : Int) ^ 4 * (p.v : Int) := by
      intro r; unfold active
      by_cases hw : W r r = 0
      · rw [sumInt_eq_zero (fun i => by rw [if_pos hw, Int.zero_mul])]
        exact Int.mul_nonneg (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 4) (by omega : (0 : Int) ≤ p.v)
      · have hr : inG p A r := by
          change (if G_ind p A r = 1 ∧ G_ind p A r = 1 ∧ 0 < P_arr A r r then (1 : Int) else 0) ≠ 0 at hw
          by_cases h : G_ind p A r = 1 ∧ G_ind p A r = 1 ∧ 0 < P_arr A r r
          · exact (hG_iff r).mp h.1
          · simp [h] at hw
        have heq : sumInt p.N (fun i => (if W r r = 0 then 0 else P_arr A r i) * (if W r r = 0 then 0 else P_arr A r i)) =
            norm2 (P_arr A r) := by
          unfold norm2 sq; apply sumInt_congr; intro i; rw [if_neg hw]
        rw [heq]; exact P_norm2_on_G0 p A hcov r hr.1
    have hs := sumInt_mono hrow
    rw [sumInt_const] at hs
    have eR : (p.N : Int) * ((p.L : Int) ^ 4 * (p.v : Int)) = (p.L : Int) ^ 4 * (p.N : Int) * (p.v : Int) := by ac_rfl
    change budgetV ≤ _ at hs
    omega
  have hmask : ∀ r, W r r = 0 → ∀ s, W r s = 0 := by
    intro r hr s
    have hPrr : P_arr A r r = 1 := by
      unfold P_arr m_arr; rw [if_pos rfl]
      have h1 : (fun c => ind (A r c = A r c)) = fun _ => 1 := funext (fun _ => by unfold ind; simp)
      rw [h1, sumInt_const, Int.mul_one]; omega
    have hr0 : G_ind p A r ≠ 1 := by
      intro h1
      have hw1 : W r r = 1 := by
        change (if G_ind p A r = 1 ∧ G_ind p A r = 1 ∧ 0 < P_arr A r r then (1 : Int) else 0) = 1
        rw [if_pos ⟨h1, h1, by omega⟩]
      omega
    change (if G_ind p A r = 1 ∧ _ then (1 : Int) else 0) = 0
    rw [if_neg (fun h => hr0 h.1)]
  have hcauchy : sq ((p.v : Int) * massV - outerV) ≤ budgetV * energyV := by
    have hcross := cross_eq (P_arr A) W (p.v : Int) hmask
    have hdiff : (p.v : Int) * massV - outerV =
        -sumInt p.N (fun r => sumInt p.N (fun i => active (P_arr A) W r i * DivCounting.Q (P_arr A) W r i)) := by
      change (p.v : Int) * mass (P_arr A) W - outerError (P_arr A) W (p.v : Int) = _
      omega
    rw [hdiff]
    have hneg : sq (-sumInt p.N (fun r => sumInt p.N (fun i => active (P_arr A) W r i * DivCounting.Q (P_arr A) W r i))) =
        sq (pair (active (P_arr A) W) (DivCounting.Q (P_arr A) W)) := by
      unfold sq pair; exact Int.neg_mul_neg _ _
    rw [hneg]
    exact pair_cauchy (active (P_arr A) W) (DivCounting.Q (P_arr A) W)
  have hmass_ub : 100 * massV ≤ (p.N : Int) * (p.v : Int) :=
    section4_cauchy_closure (p.v : Int) (p.N : Int) (p.L : Int) massV outerV budgetV energyV
      hvpos hNpos hL hcauchy houter hbudget henergy
      (sumInt_nonneg (fun _ => sumInt_nonneg (fun _ => int_sq_nonneg _)))
      (sumInt_nonneg (fun _ => sumInt_nonneg (fun _ => int_sq_nonneg _)))
  -- Step 4: Lower bound 69 * N * v ≤ 100 * massV (via DivCounting.cut_identity_G_F + psd_subset_lower_bound + G_size_ge!)
  let F0 : Fin p.N → Int := fun r => 1 - G_ind p A r
  have hG01 : ∀ r, G_ind p A r = 0 ∨ G_ind p A r = 1 := fun r => by unfold G_ind; split <;> simp
  have hF01 : ∀ r, F0 r = 0 ∨ F0 r = 1 := fun r => by dsimp only [F0]; rcases hG01 r with h | h <;> omega
  have hcut := cut_identity_G_F A (G_ind p A)
  have hpsd := psd_subset_lower_bound A F0 hF01
  -- massV ≥ ∑_{G^2} P_arr
  have hmass_ge_G2 : sumInt p.N (fun r => sumInt p.N (fun s => G_ind p A r * G_ind p A s * P_arr A r s)) ≤ massV := by
    dsimp only [massV]; unfold mass
    apply sumInt_mono; intro r; apply sumInt_mono; intro s
    change G_ind p A r * G_ind p A s * P_arr A r s ≤
      (if G_ind p A r = 1 ∧ G_ind p A s = 1 ∧ 0 < P_arr A r s then (1 : Int) else 0) * P_arr A r s
    rcases hG01 r with hr0 | hr1 <;> rcases hG01 s with hs0 | hs1
    · rw [hr0, Int.zero_mul, Int.zero_mul, if_neg (by omega), Int.zero_mul]; exact Int.le_refl 0
    · rw [hr0, Int.zero_mul, Int.zero_mul, if_neg (by omega), Int.zero_mul]; exact Int.le_refl 0
    · rw [hs0, Int.mul_zero, Int.zero_mul, if_neg (by omega), Int.zero_mul]; exact Int.le_refl 0
    · rw [hr1, hs1, Int.one_mul, Int.one_mul]
      by_cases hp : 0 < P_arr A r s
      · rw [if_pos ⟨rfl, rfl, hp⟩, Int.one_mul]; exact Int.le_refl _
      · rw [if_neg (by omega), Int.zero_mul]; omega
  -- Evaluate row sums via DivCounting.row_sum_P
  let E_int : Int := (p.N : Int) - (p.v : Int) * (p.v : Int)
  have hEnn : 0 ≤ E_int := by
    have := p.hv_le_N; have : ((p.v * p.v : Nat) : Int) = (p.v : Int) * (p.v : Int) := by simp
    dsimp only [E_int]; omega
  have hG_rowsum : sumInt p.N (G_ind p A) * ((p.v : Int) - E_int) ≤
      sumInt p.N (fun r => G_ind p A r * sumInt p.N (fun s => P_arr A r s)) := by
    rw [← sumInt_mul_right]
    apply sumInt_mono; intro r
    rw [row_sum_P]
    have hh := h_nonneg A hcov r
    rcases hG01 r with hr0 | hr1
    · rw [hr0, Int.zero_mul, Int.zero_mul]; exact Int.le_refl 0
    · rw [hr1, Int.one_mul, Int.one_mul]; dsimp only [E_int]; omega
  have hF_rowsum : sumInt p.N (fun r => F0 r * sumInt p.N (fun s => P_arr A r s)) ≤
      sumInt p.N F0 * (p.v : Int) + sumInt p.N (fun r => h_arr A r) := by
    have hpt : ∀ r, F0 r * sumInt p.N (fun s => P_arr A r s) ≤ F0 r * (p.v : Int) + h_arr A r := by
      intro r; rw [row_sum_P]
      have hh := h_nonneg A hcov r
      rcases hF01 r with hf0 | hf1
      · rw [hf0, Int.zero_mul, Int.zero_mul, Int.zero_add]; exact hh
      · rw [hf1, Int.one_mul, Int.one_mul]; dsimp only [E_int] at hEnn ⊢; omega
    have hs := sumInt_mono hpt
    rw [sumInt_add, sumInt_mul_right] at hs; exact hs
  have hG_sz := G_size_ge p A hcov
  have hF_sz : sumInt p.N F0 = (p.N : Int) - sumInt p.N (G_ind p A) := by
    dsimp only [F0]; rw [sumInt_sub, sumInt_const, Int.mul_one]
  -- Bound E_int ≤ 2 L q^2 and ∑ h ≤ 8 N L q^2 => N * E_int + ∑ h ≤ 10 N L q^2 ≤ (1/100) N v.
  have h10_small : 100 * ((p.N : Int) * E_int + sumInt p.N (fun r => h_arr A r)) ≤ (p.N : Int) * (p.v : Int) := by
    have hEub : E_int ≤ 2 * (p.L : Int) * (p.q : Int) ^ 2 := by
      have h1 := p.E_le_two_L_q2; unfold Params.E at h1
      have _hle := p.hv_le_N
      have _hc1 : ((p.v * p.v : Nat) : Int) = (p.v : Int) * (p.v : Int) := by simp
      have hc2 : ((2 * p.L * p.q ^ 2 : Nat) : Int) = 2 * (p.L : Int) * (p.q : Int) ^ 2 := by
        rw [Int.ofNat_mul, Int.ofNat_mul, cast_nat_pow]; rfl
      dsimp only [E_int]; omega
    have hsh : sumInt p.N (fun r => h_arr A r) ≤ 8 * (p.N : Int) * ((p.L : Int) * (p.q : Int) ^ 2) := by
      have hs := sum_h_le A hcov
      have hk : ((p.v + 2 : Nat) : Int) ≤ 2 * (p.v : Int) := by have := p.k_le_two_v; unfold Params.k at this; omega
      have hvE : (p.v : Int) + E_int ≤ 2 * (p.v : Int) := by
        have := p.v_add_E_le_two_v; unfold Params.E at this
        have _hle := p.hv_le_N; have _hc : ((p.v * p.v : Nat) : Int) = (p.v : Int) * (p.v : Int) := by simp
        dsimp only [E_int]; omega
      have hv2N : (p.v : Int) * (p.v : Int) ≤ (p.N : Int) := by
        have _hle := p.hv_le_N
        have _hc : ((p.v * p.v : Nat) : Int) = (p.v : Int) * (p.v : Int) := by simp
        omega
      have h1 := Int.mul_le_mul hk hvE (by omega) (by omega)
      have h2 := Int.mul_le_mul h1 hEub hEnn (Int.mul_nonneg (by omega) (by omega))
      have h3 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hv2N (by omega : (0 : Int) ≤ 8))
        (Int.mul_nonneg (by omega : 0 ≤ (p.L : Int)) (int_pow_nonneg (by omega : (0 : Int) ≤ p.q) 2))
      have e1 : 2 * (p.v : Int) * (2 * (p.v : Int)) * (2 * (p.L : Int) * (p.q : Int) ^ 2) =
          8 * ((p.v : Int) * (p.v : Int)) * ((p.L : Int) * (p.q : Int) ^ 2) := by
        have : 2 * (p.v : Int) * (2 * (p.v : Int)) * (2 * (p.L : Int) * (p.q : Int) ^ 2) =
            (2 * 2 * 2) * ((p.v : Int) * (p.v : Int)) * ((p.L : Int) * (p.q : Int) ^ 2) := by ac_rfl
        rw [this]; rfl
      change sumInt p.N (fun r => h_arr A r) ≤ ((p.v + 2 : Nat) : Int) * ((p.v : Int) + E_int) * E_int at hs
      omega
    have h1000L_q : 1000 * (p.L : Int) ≤ (p.q : Int) := by
      have h1 : 1000 * (p.L : Int) ≤ (p.L : Int) ^ 2 := by
        have : (p.L : Int) ^ 2 = (p.L : Int) * (p.L : Int) := by simp [Int.pow_succ, int_pow_zero]
        rw [this]; exact Int.mul_le_mul_of_nonneg_right hL (by omega)
      have h2 : (p.L : Int) ^ 2 ≤ (p.q : Int) := by
        have := Nat.le_trans (p.L_pow_mono (m := 2) (n := 100000) (by decide)) p.L100000_le_q
        rw [← cast_nat_pow]; omega
      omega
    have hq3v : (p.q : Int) * (p.q : Int) ^ 2 ≤ (p.v : Int) := by
      have hq3 : ((p.q ^ 3 : Nat) : Int) ≤ (p.v : Int) := by have := p.q3_le_v; omega
      rw [cast_nat_pow] at hq3
      have hp : (p.q : Int) ^ 3 = (p.q : Int) * (p.q : Int) ^ 2 := by rw [Int.pow_succ, Int.mul_comm]
      omega
    have h1000Lq2 : 1000 * ((p.L : Int) * (p.q : Int) ^ 2) ≤ (p.v : Int) := by
      have hm := Int.mul_le_mul_of_nonneg_right h1000L_q (int_pow_nonneg (by omega : (0 : Int) ≤ p.q) 2)
      have e1 : 1000 * ((p.L : Int) * (p.q : Int) ^ 2) = 1000 * (p.L : Int) * (p.q : Int) ^ 2 := by ac_rfl
      omega
    have hN_E := Int.mul_le_mul_of_nonneg_left hEub (by omega : 0 ≤ (p.N : Int))
    have hN_v := Int.mul_le_mul_of_nonneg_left h1000Lq2 (by omega : 0 ≤ (p.N : Int))
    have e1 : (p.N : Int) * (2 * (p.L : Int) * (p.q : Int) ^ 2) = 2 * ((p.N : Int) * ((p.L : Int) * (p.q : Int) ^ 2)) := by ac_rfl
    have e2 : 8 * (p.N : Int) * ((p.L : Int) * (p.q : Int) ^ 2) = 8 * ((p.N : Int) * ((p.L : Int) * (p.q : Int) ^ 2)) := by ac_rfl
    have e3 : (p.N : Int) * (1000 * ((p.L : Int) * (p.q : Int) ^ 2)) = 100 * (10 * ((p.N : Int) * ((p.L : Int) * (p.q : Int) ^ 2))) := by
      have : (1000 : Int) = 100 * 10 := rfl; rw [this]; ac_rfl
    omega
  -- Combine lower bound: 100 * massV ≥ 100 * (|G| v - 2 |F0| v - |G| E - ∑ h) ≥ 70 N v - N v = 69 N v.
  have hG_le_N : sumInt p.N (G_ind p A) ≤ (p.N : Int) := by
    have h1 : sumInt p.N (G_ind p A) ≤ sumInt p.N (fun _ => (1 : Int)) :=
      sumInt_mono (fun r => by unfold G_ind; split <;> omega)
    rw [sumInt_const, Int.mul_one] at h1; exact h1
  have hGE : sumInt p.N (G_ind p A) * E_int ≤ (p.N : Int) * E_int :=
    Int.mul_le_mul_of_nonneg_right hG_le_N hEnn
  have h70 : 7 * (p.N : Int) * (p.v : Int) ≤ 10 * (sumInt p.N (G_ind p A) * (p.v : Int) - 2 * (sumInt p.N F0 * (p.v : Int))) := by
    rw [hF_sz, Int.sub_mul]
    have hm := Int.mul_le_mul_of_nonneg_right hG_sz (by omega : 0 ≤ (p.v : Int))
    rw [Int.mul_sub]
    have e1 : 10 * (sumInt p.N (G_ind p A) * (p.v : Int)) = (10 * sumInt p.N (G_ind p A)) * (p.v : Int) := by ac_rfl
    have e2 : 9 * (p.N : Int) * (p.v : Int) = 9 * ((p.N : Int) * (p.v : Int)) := by ac_rfl
    have e3 : 7 * (p.N : Int) * (p.v : Int) = 7 * ((p.N : Int) * (p.v : Int)) := by ac_rfl
    omega
  have hmass_lb : 69 * ((p.N : Int) * (p.v : Int)) ≤ 100 * massV := by
    rw [Int.mul_sub] at hG_rowsum
    have hpsdv : -(sumInt p.N F0 * (p.v : Int)) ≤ sumInt p.N (fun r => sumInt p.N (fun s => F0 r * F0 s * P_arr A r s)) := by
      rw [Int.mul_comm (sumInt p.N F0) (p.v : Int), ← Int.neg_mul]; exact hpsd
    change sumInt p.N (fun r => sumInt p.N (fun s => F0 r * F0 s * P_arr A r s)) =
      (sumInt p.N (fun r => F0 r * sumInt p.N (fun s => P_arr A r s)) -
       sumInt p.N (fun r => G_ind p A r * sumInt p.N (fun s => P_arr A r s))) +
      sumInt p.N (fun r => sumInt p.N (fun s => G_ind p A r * G_ind p A s * P_arr A r s)) at hcut
    have hG2_lb : sumInt p.N (G_ind p A) * (p.v : Int) - 2 * (sumInt p.N F0 * (p.v : Int)) -
        ((p.N : Int) * E_int + sumInt p.N (fun r => h_arr A r)) ≤ massV := by omega
    have hm100 := Int.mul_le_mul_of_nonneg_left hG2_lb (by omega : (0 : Int) ≤ 100)
    rw [Int.mul_sub] at hm100
    have e70 : 10 * (7 * (p.N : Int) * (p.v : Int)) = 70 * ((p.N : Int) * (p.v : Int)) := by
      have : (70 : Int) = 10 * 7 := rfl; rw [this]; ac_rfl
    have _e100 : 100 * (sumInt p.N (G_ind p A) * (p.v : Int) - 2 * (sumInt p.N F0 * (p.v : Int))) =
        10 * (10 * (sumInt p.N (G_ind p A) * (p.v : Int) - 2 * (sumInt p.N F0 * (p.v : Int)))) := by
      have : (100 : Int) = 10 * 10 := rfl; rw [this]; ac_rfl
    have _h700 := Int.mul_le_mul_of_nonneg_left h70 (by omega : (0 : Int) ≤ 10)
    omega
  -- Final contradiction: 69 * N * v ≤ 100 * massV ≤ N * v with N * v > 0.
  have hNv_pos : 0 < (p.N : Int) * (p.v : Int) := Int.mul_pos hNpos hvpos
  omega

end Section4

/-! ## Complete End-to-End Covering-Array Divergence Theorem -/

/-- **Main Theorem (Proof.md, End-to-End Core Lean 4.9.0 Proof)**:
    For every integer `L ≥ 1000`, every integer `v ≥ 2 ^ (L ^ 499)`, and every
    strength-two covering array `A : Fin N → Fin (v + 2) → Fin v` (with arbitrary
    symbol frequencies and arbitrary coincident indexed rows),
      `L^3 * v^2 < (N - v^2)^3`,
    i.e., `N - v^2 > L * v^(2/3)`.
    In particular, for every real `L_real ≥ 1000` and integer `v` with `log_2(v) ≥ L_real^500`,
    taking `L = ceil(L_real)` gives `L^499 < L_real^500 ≤ log_2(v)`, hence `N - v^2 > L_real * v^(2/3)`. -/
theorem covering_array_divergence
    (N v L : Nat) (A : Fin N → Fin (v + 2) → Fin v)
    (hcov : IsCoveringArray A)
    (hL : 1000 ≤ L)
    (hv : 2 ^ (L ^ 499) ≤ v) :
    (L : Int) ^ 3 * ((v : Int) ^ 2) < ((N : Int) - (v : Int) ^ 2) ^ 3 := by
  have hv2N : v * v ≤ N := v2_le_N A hcov
  by_cases hgt : (L : Int) ^ 3 * ((v : Int) ^ 2) < ((N : Int) - (v : Int) ^ 2) ^ 3
  · exact hgt
  · exfalso
    rcases exists_nat_root 300 (by decide) v with ⟨r, hr_lo, hr_hi⟩
    have hE_cast : ((N - v * v : Nat) : Int) = (N : Int) - (v : Int) ^ 2 := by
      have hc : ((v * v : Nat) : Int) = (v : Int) ^ 2 := by simp [Int.pow_succ, int_pow_zero]
      omega
    have hE_ub : ((N - v * v : Nat) : Int) ^ 3 ≤ (L : Int) ^ 3 * ((v : Int) ^ 2) := by
      rw [hE_cast]; omega
    let p : Params := ⟨N, v, L, r, hL, hv, hv2N, hE_ub, hr_lo, hr_hi⟩
    exact contradiction_of_params p A hcov

#print axioms covering_array_divergence
end DivLean
