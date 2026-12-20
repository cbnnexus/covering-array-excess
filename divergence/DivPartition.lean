import DivRows

/-!
Core Lean 4.9.0 end-to-end formalization of Proof.md — Module 3: DivPartition.
Section 2: One partition of any nonempty subset `T ⊆ G` of size `t ≤ L^4 * v`.
Proves:
  - `BT_op_bound`: operator-norm bound `||B_T d||^2 ≤ 4 * L^4 * v * ||d||^2`.
  - `eq5_decomp` and `eq5_err_bound_general`: exact integer decomposition (5) for
    `H = L^22` and `H = L^80` with squared error bounds.
  - `K_int_energy_lt`: strict upper bound `rowEnergy K_int < L^17 * v^6`.
  - `exists_good_partition`: constructive partition `lbl : Fin t → Nat` with
    `∀ i, lbl i < p.r` and `L^136 * ||(nI - Q) P_T||_F^2 ≤ n^2 * v^2` (Eq. 6).
Zero real numbers, zero rationals, zero logarithms, zero Mathlib.
-/
namespace DivLean
open DivCounting DivAveraging DivClasses
set_option maxHeartbeats 3000000

/-! ## General Helpers for Flattening, Injective Subsets, and Casts -/

theorem cast_nat_pow (a : Nat) : ∀ m : Nat, ((a ^ m : Nat) : Int) = (a : Int) ^ m
  | 0 => rfl
  | m + 1 => by rw [Nat.pow_succ, Int.pow_succ, Int.ofNat_mul, cast_nat_pow a m]

theorem int_pow_mono_L (p : Params) {m n : Nat} (h : m ≤ n) :
    (p.L : Int) ^ m ≤ (p.L : Int) ^ n := by
  have h1 := p.L_pow_mono h
  rw [← cast_nat_pow, ← cast_nat_pow]
  omega

theorem int_le_pow_L (p : Params) {n : Nat} (hn : 1 ≤ n) :
    (p.L : Int) ≤ (p.L : Int) ^ n := by
  have h := int_pow_mono_L p hn
  have h1 : (p.L : Int) ^ 1 = (p.L : Int) := by rw [Int.pow_succ, int_pow_zero, Int.one_mul]
  rw [h1] at h
  exact h

theorem sumInt_flatten {m v : Nat} (hv : 0 < v) (g : Fin m → Fin v → Int) :
    sumInt (m * v) (fun idx =>
      g ⟨idx.val / v, div_lt_of_lt_mul_right idx.isLt⟩
        ⟨idx.val % v, Nat.mod_lt _ hv⟩) =
    sumInt m (fun c => sumInt v (fun a => g c a)) := by
  induction m with
  | zero =>
    have h0 : ∀ (a : Nat) (ha : a = 0 * v), sumInt a (fun idx : Fin a =>
        g ⟨idx.val / v, div_lt_of_lt_mul_right (Nat.lt_of_lt_of_eq idx.isLt ha)⟩
          ⟨idx.val % v, Nat.mod_lt _ hv⟩) = 0 := by
      intro a ha
      have ha0 : a = 0 := by rw [ha, Nat.zero_mul]
      subst ha0; rfl
    exact h0 (0 * v) rfl
  | succ m ih =>
    have hmul : (m + 1) * v = m * v + v := Nat.succ_mul m v
    have hstep : ∀ (a : Nat) (ha : a = (m + 1) * v),
        sumInt a (fun idx : Fin a =>
          g ⟨idx.val / v, div_lt_of_lt_mul_right (Nat.lt_of_lt_of_eq idx.isLt ha)⟩
            ⟨idx.val % v, Nat.mod_lt _ hv⟩) =
        sumInt (m * v) (fun idx : Fin (m * v) =>
          g ⟨idx.val / v, Nat.lt_of_lt_of_le (div_lt_of_lt_mul_right idx.isLt) (Nat.le_succ m)⟩
            ⟨idx.val % v, Nat.mod_lt _ hv⟩) +
        sumInt v (fun a : Fin v => g (Fin.last m) a) := by
      intro a ha
      have ha' : a = m * v + v := by rw [ha, hmul]
      subst ha'
      rw [sumInt_add_split]
      congr 1
      apply sumInt_congr; intro a
      have hdiv : (m * v + a.val) / v = m := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hv, Nat.div_eq_of_lt a.isLt, Nat.zero_add]
      have hmod : (m * v + a.val) % v = a.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
      have hf1 : (⟨(m * v + a.val) / v, div_lt_of_lt_mul_right (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left a.isLt (m * v)) ha)⟩ : Fin (m + 1)) = Fin.last m :=
        Fin.ext hdiv
      have hf2 : (⟨(m * v + a.val) % v, Nat.mod_lt _ hv⟩ : Fin v) = a := Fin.ext hmod
      rw [hf1, hf2]
    rw [hstep ((m + 1) * v) rfl]
    have hih := ih (fun c => g c.castSucc)
    simp only [sumInt]
    rw [← hih]
    congr 1

theorem sumInt_inj_le {t N : Nat} (idx : Fin t → Fin N)
    (hinj : ∀ i j, idx i = idx j → i = j)
    (f : Fin N → Int) (hf : ∀ r, 0 ≤ f r) :
    sumInt t (fun i => f (idx i)) ≤ sumInt N f := by
  have hexp : sumInt t (fun i => f (idx i)) =
      sumInt N (fun r => sumInt t (fun i => if idx i = r then 1 else 0) * f r) := by
    have h1 : ∀ i, f (idx i) = sumInt N (fun r => (if idx i = r then 1 else 0) * f r) := by
      intro i
      have he : (fun r => (if idx i = r then (1 : Int) else 0) * f r) =
          (fun r => if idx i = r then f r else 0) := by
        funext r; by_cases h : idx i = r <;> simp [h]
      rw [he, sumInt_delta_sym (idx i) f]
    rw [sumInt_congr h1, sumInt_swap]
    apply sumInt_congr; intro r
    rw [sumInt_mul_right]
  rw [hexp]
  apply sumInt_mono; intro r
  have hcnt : sumInt t (fun i => if idx i = r then (1 : Int) else 0) ≤ 1 := by
    -- Either some i0 maps to r, or none does
    have hdec : (∃ i0 : Fin t, idx i0 = r) ∨ (∀ i : Fin t, idx i ≠ r) := by
      clear f hf hexp
      induction t with
      | zero => exact Or.inr (fun i => Fin.elim0 i)
      | succ t ih =>
        by_cases hlast : idx (Fin.last t) = r
        · exact Or.inl ⟨Fin.last t, hlast⟩
        · rcases ih (fun i => idx i.castSucc) (fun i j h => by
            have := hinj i.castSucc j.castSucc h
            exact Fin.castSucc_inj.mp this) with ⟨i0, hi0⟩ | hnone
          · exact Or.inl ⟨i0.castSucc, hi0⟩
          · refine Or.inr (fun i => ?_)
            cases i using Fin.lastCases with
            | last => exact hlast
            | cast j => exact hnone j
    rcases hdec with ⟨i0, hi0⟩ | hnone
    · have heq : (fun i => if idx i = r then (1 : Int) else 0) =
          (fun i => if i = i0 then (1 : Int) else 0) := by
        funext i
        by_cases h : i = i0
        · subst h; rw [if_pos hi0, if_pos rfl]
        · have hne : idx i ≠ r := fun he => h (hinj i i0 (he.trans hi0.symm))
          rw [if_neg hne, if_neg h]
      rw [heq, sumInt_delta i0 (fun _ => 1)]; exact Int.le_refl 1
    · rw [sumInt_eq_zero (fun i => if_neg (hnone i))]; omega
  have hm := Int.mul_le_mul_of_nonneg_right hcnt (hf r)
  omega

theorem sq_sum3_le (x y z : Int) : sq (x + y + z) ≤ 3 * (sq x + sq y + sq z) := by
  have h1 := int_sq_nonneg (x - y)
  have h2 := int_sq_nonneg (y - z)
  have h3 := int_sq_nonneg (z - x)
  unfold sq
  rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
      Int.mul_add, Int.mul_add]
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at h1 h2 h3
  have c1 : y * x = x * y := Int.mul_comm _ _
  have c2 : z * y = y * z := Int.mul_comm _ _
  have c3 : z * x = x * z := Int.mul_comm _ _
  omega

theorem sq_sum3_244 (x y z : Int) : sq (x + y + z) ≤ 2 * sq x + 4 * sq y + 4 * sq z := by
  have h1 := int_sq_nonneg (x - (y + z))
  have h2 := int_sq_nonneg (y - z)
  unfold sq
  rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
      Int.mul_add, Int.mul_add]
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add,
      Int.add_mul, Int.add_mul] at h1
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at h2
  have c1 : y * x = x * y := Int.mul_comm _ _
  have c2 : z * y = y * z := Int.mul_comm _ _
  have c3 : z * x = x * z := Int.mul_comm _ _
  omega

/-- Finite pigeonhole for `sumInt`: if `t * B < sumInt t f`, then `∃ i, B < f i`. -/
theorem exists_gt_of_sum_gt {t : Nat} (f : Fin t → Int) (B : Int)
    (h : (t : Int) * B < sumInt t f) : ∃ i : Fin t, B < f i := by
  induction t with
  | zero => simp [sumInt] at h
  | succ t ih =>
    simp only [sumInt] at h
    by_cases hlast : B < f (Fin.last t)
    · exact ⟨Fin.last t, hlast⟩
    · have ht1 : ((t + 1 : Nat) : Int) * B = (t : Int) * B + B := by
        have : ((t + 1 : Nat) : Int) = (t : Int) + 1 := by omega
        rw [this, Int.add_mul, Int.one_mul]
      have hsub : (t : Int) * B < sumInt t (fun i => f i.castSucc) := by omega
      rcases ih (fun i => f i.castSucc) hsub with ⟨i0, hi0⟩
      exact ⟨i0.castSucc, hi0⟩

/-! ## Section 2 Objects on a Nonempty Subset `T ⊆ G` -/

section SubsetT
variable (p : Params) (A : Fin p.N → Fin (p.v + 2) → Fin p.v) (hcov : IsCoveringArray A)
variable {t : Nat} (ht_ub : (t : Int) ≤ (p.L : Int) ^ 4 * (p.v : Int))
variable (idx : Fin t → Fin p.N) (hinj : ∀ i j, idx i = idx j → i = j)
variable (hT : ∀ i, inG p A (idx i))

def P_sub : Mat t := fun i j => P_arr A (idx i) (idx j)
def P_TN : Rect t p.N := fun i w => P_arr A (idx i) w

def blkCol (bIdx : Fin ((p.v + 2) * p.v)) : Fin (p.v + 2) :=
  ⟨bIdx.val / p.v, div_lt_of_lt_mul_right bIdx.isLt⟩

def blkSym (bIdx : Fin ((p.v + 2) * p.v)) : Fin p.v :=
  ⟨bIdx.val % p.v, Nat.mod_lt _ p.v_pos⟩

theorem sumInt_flatten_blk (g : Fin (p.v + 2) → Fin p.v → Int) :
    sumInt ((p.v + 2) * p.v) (fun bIdx => g (blkCol p bIdx) (blkSym p bIdx)) =
    sumInt (p.v + 2) (fun c => sumInt p.v (fun a => g c a)) :=
  sumInt_flatten p.v_pos g

def B_T : Rect t ((p.v + 2) * p.v) :=
  fun i bIdx => B_arr A (idx i) (blkCol p bIdx) (blkSym p bIdx)

def inIH (H : Int) (c : Fin (p.v + 2)) (a : Fin p.v) : Prop :=
  isNonLight p A c a ∧ exc A c a ≤ H * (p.q : Int)

instance (H : Int) (c : Fin (p.v + 2)) (a : Fin p.v) : Decidable (inIH p A H c a) :=
  inferInstanceAs (Decidable (_ ∧ _))

def A_IH (H : Int) : Rect t ((p.v + 2) * p.v) :=
  fun i bIdx =>
    if inIH p A H (blkCol p bIdx) (blkSym p bIdx) then
      B_arr A (idx i) (blkCol p bIdx) (blkSym p bIdx)
    else 0

def y_IH (H : Int) (r : Fin p.N) : Fin ((p.v + 2) * p.v) → Int :=
  fun bIdx =>
    if inIH p A H (blkCol p bIdx) (blkSym p bIdx) then
      Y_arr A r (blkCol p bIdx) (blkSym p bIdx)
    else 0

def e_vec (H : Int) (r : Fin p.N) : Fin t → Int :=
  fun i => (p.v : Int) * P_arr A (idx i) r -
    (product (A_IH p A idx H) (y_IH p A H r) i - product (P_TN p A idx) (P_arr A r) i)

/-- Operator bound on `B_T`: `||B_T d||^2 ≤ 4 * L^4 * v * ||d||^2`. -/
theorem BT_op_bound (d : Fin ((p.v + 2) * p.v) → Int) :
    norm2 (product (B_T p A idx) d) ≤ 4 * (p.L : Int) ^ 4 * (p.v : Int) * norm2 d := by
  have hvpos := p.v_pos
  have hLpos : (0 : Int) < p.L := by have := p.L_pos; omega
  have hCnn : 0 ≤ 4 * (p.L : Int) ^ 4 * (p.v : Int) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (int_pow_nonneg (by omega) 4)) (by omega)
  apply op_norm_transpose (B_T p A idx) (4 * (p.L : Int) ^ 4 * (p.v : Int)) hCnn _ d
  intro z
  -- Expand ||B_T^t z||^2 = ∑_{i, j} z i * z j * (v δ_{ij} + P_sub i j + 1)
  have hgram : norm2 (fun bIdx => sumInt t (fun i => B_T p A idx i bIdx * z i)) =
      (p.v : Int) * norm2 z +
      sumInt t (fun i => sumInt t (fun j => P_sub p A idx i j * (z i * z j))) +
      sq (sumInt t z) := by
    unfold norm2
    have h1 : ∀ bIdx, sq (sumInt t (fun i => B_T p A idx i bIdx * z i)) =
        sumInt t (fun i => sumInt t (fun j => B_T p A idx i bIdx * z i * (B_T p A idx j bIdx * z j))) :=
      fun bIdx => expand_sq (fun i => B_T p A idx i bIdx * z i)
    rw [sumInt_congr h1, sumInt_swap]
    have h2 : ∀ i, sumInt ((p.v + 2) * p.v) (fun bIdx => sumInt t (fun j =>
          B_T p A idx i bIdx * z i * (B_T p A idx j bIdx * z j))) =
        sumInt t (fun j => z i * z j * m_arr A (idx i) (idx j)) := by
      intro i
      rw [sumInt_swap]
      apply sumInt_congr; intro j
      rw [m_eq_BBt A (idx i) (idx j), ← sumInt_flatten hvpos (fun c a => B_arr A (idx i) c a * B_arr A (idx j) c a),
          ← sumInt_mul_left]
      apply sumInt_congr; intro bIdx
      unfold B_T blkCol blkSym; ac_rfl
    rw [sumInt_congr h2]
    have hsplit : ∀ i j, z i * z j * m_arr A (idx i) (idx j) =
        (if i = j then (p.v : Int) * sq (z i) else 0) +
        P_sub p A idx i j * (z i * z j) + z i * z j := by
      intro i j
      unfold P_sub P_arr
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, sq]; rw [Int.sub_mul, Int.sub_mul, Int.one_mul]
        have hc : m_arr A (idx i) (idx i) * (z i * z i) = z i * z i * m_arr A (idx i) (idx i) := Int.mul_comm _ _
        omega
      · have hne : idx i ≠ idx j := fun h => hij (hinj i j h)
        simp only [hij, hne, ↓reduceIte, Int.sub_zero, Int.zero_add]
        rw [Int.sub_mul, Int.one_mul]
        have hc : z i * z j * m_arr A (idx i) (idx j) = m_arr A (idx i) (idx j) * (z i * z j) := Int.mul_comm _ _
        omega
    rw [sumInt_congr (fun i => sumInt_congr (fun j => hsplit i j))]
    simp only [sumInt_add]
    have hdiag : sumInt t (fun i => sumInt t (fun j => if i = j then (p.v : Int) * sq (z i) else 0)) =
        (p.v : Int) * sumInt t (fun i => sq (z i)) := by
      have hr : ∀ i, sumInt t (fun j => if i = j then (p.v : Int) * sq (z i) else 0) = (p.v : Int) * sq (z i) :=
        fun i => sumInt_delta_sym i (fun _ => (p.v : Int) * sq (z i))
      rw [sumInt_congr hr, sumInt_mul_left]
    rw [hdiag, ← expand_sq]
  rw [hgram]
  -- Bound ∑ P_sub i j (z i z j) ≤ L^4 v * norm2 z
  have hP_bd : sumInt t (fun i => sumInt t (fun j => P_sub p A idx i j * (z i * z j))) ≤
      (p.L : Int) ^ 4 * (p.v : Int) * norm2 z := by
    have hpt : ∀ i j, 2 * (P_sub p A idx i j * (z i * z j)) ≤
        sq (P_sub p A idx i j) * (sq (z i) + sq (z j)) := by
      intro i j
      have ⟨ha1, ha2⟩ := int_abs_le_sq (P_sub p A idx i j)
      have hsqnn := sq_pos (P_sub p A idx i j)
      have ⟨ht1, ht2⟩ := two_mul_abs_le_sq_add (z i) (z j)
      by_cases hxy : 0 ≤ z i * z j
      · have hmul := Int.mul_le_mul_of_nonneg_right ha1 hxy
        have hmul2 := Int.mul_le_mul_of_nonneg_left ht1 hsqnn
        have e1 : sq (P_sub p A idx i j) * (2 * (z i * z j)) = 2 * (sq (P_sub p A idx i j) * (z i * z j)) := by ac_rfl
        unfold sq at *; omega
      · have hmul := Int.mul_le_mul_of_nonneg_right ha2 (by omega : 0 ≤ -(z i * z j))
        have hmul2 := Int.mul_le_mul_of_nonneg_left ht2 hsqnn
        have en1 : (-P_sub p A idx i j) * (-(z i * z j)) = P_sub p A idx i j * (z i * z j) := Int.neg_mul_neg _ _
        have en2 : sq (P_sub p A idx i j) * (-(2 * (z i * z j))) = 2 * (sq (P_sub p A idx i j) * (-(z i * z j))) := by
          rw [Int.mul_neg, Int.mul_neg, Int.mul_neg]
          have : sq (P_sub p A idx i j) * (2 * (z i * z j)) = 2 * (sq (P_sub p A idx i j) * (z i * z j)) := by ac_rfl
          omega
        unfold sq at *; omega
    have hsum := sumInt_mono (fun i => sumInt_mono (fun j => hpt i j))
    have hL2 : sumInt t (fun i => sumInt t (fun j => 2 * (P_sub p A idx i j * (z i * z j)))) =
        2 * sumInt t (fun i => sumInt t (fun j => P_sub p A idx i j * (z i * z j))) := by
      rw [sumInt_congr (fun i => sumInt_mul_left 2 _), sumInt_mul_left]
    rw [hL2] at hsum
    have hPsym : ∀ i j, P_sub p A idx i j = P_sub p A idx j i := by
      intro i j; unfold P_sub P_arr m_arr
      have hm : sumInt (p.v + 2) (fun c => ind (A (idx i) c = A (idx j) c)) =
          sumInt (p.v + 2) (fun c => ind (A (idx j) c = A (idx i) c)) := by
        apply sumInt_congr; intro c; unfold ind
        by_cases h : A (idx i) c = A (idx j) c
        · simp [h]
        · have h' : A (idx j) c ≠ A (idx i) c := fun heq => h heq.symm; simp [h, h']
      have heq : (if idx i = idx j then (p.v : Int) else 0) = (if idx j = idx i then (p.v : Int) else 0) := by
        by_cases h : idx i = idx j
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (fun he => h he.symm)]
      rw [hm, heq]
    have hrhs : sumInt t (fun i => sumInt t (fun j => sq (P_sub p A idx i j) * (sq (z i) + sq (z j)))) =
        2 * sumInt t (fun i => norm2 (P_sub p A idx i) * sq (z i)) := by
      simp only [Int.mul_add, sumInt_add]
      have hA : sumInt t (fun i => sumInt t (fun j => sq (P_sub p A idx i j) * sq (z i))) =
          sumInt t (fun i => norm2 (P_sub p A idx i) * sq (z i)) := by
        apply sumInt_congr; intro i; rw [sumInt_mul_right]; rfl
      have hB : sumInt t (fun i => sumInt t (fun j => sq (P_sub p A idx i j) * sq (z j))) =
          sumInt t (fun j => norm2 (P_sub p A idx j) * sq (z j)) := by
        rw [sumInt_swap]
        apply sumInt_congr; intro j; rw [sumInt_mul_right]
        congr 1; unfold norm2; exact sumInt_congr (fun i => by rw [hPsym i j])
      rw [hA, hB]; omega
    rw [hrhs] at hsum
    have hrow_le : ∀ i, norm2 (P_sub p A idx i) ≤ (p.L : Int) ^ 4 * (p.v : Int) := fun i =>
      Int.le_trans (sumInt_inj_le idx hinj (fun w => sq (P_arr A (idx i) w)) (fun _ => sq_pos _))
        (P_norm2_on_G0 p A hcov (idx i) (hT i).1)
    have htot : sumInt t (fun i => norm2 (P_sub p A idx i) * sq (z i)) ≤
        (p.L : Int) ^ 4 * (p.v : Int) * norm2 z := by
      unfold norm2; rw [← sumInt_mul_left]
      exact sumInt_mono (fun i => Int.mul_le_mul_of_nonneg_right (hrow_le i) (sq_pos _))
    omega
  -- Bound (∑ z)^2 ≤ t * norm2 z ≤ L^4 v * norm2 z
  have hJ_bd : sq (sumInt t z) ≤ (p.L : Int) ^ 4 * (p.v : Int) * norm2 z :=
    Int.le_trans (cauchy_int t z) (Int.mul_le_mul_of_nonneg_right ht_ub (norm_pos z))
  -- Combine: (v + L^4 v + L^4 v) * norm2 z ≤ 4 L^4 v * norm2 z
  have h1 : (p.v : Int) ≤ (p.L : Int) ^ 4 * (p.v : Int) := by
    have hL4 : 1 ≤ (p.L : Int) ^ 4 := by
      have := p.L_pow_ge_one 4; rw [← cast_nat_pow]; omega
    have := Int.mul_le_mul_of_nonneg_right hL4 (by omega : 0 ≤ (p.v : Int))
    omega
  have h2 := Int.mul_le_mul_of_nonneg_right h1 (norm_pos z)
  have h3 : (p.L : Int) ^ 4 * (p.v : Int) * norm2 z +
      (p.L : Int) ^ 4 * (p.v : Int) * norm2 z +
      (p.L : Int) ^ 4 * (p.v : Int) * norm2 z ≤
      4 * (p.L : Int) ^ 4 * (p.v : Int) * norm2 z := by
    have hnn := Int.mul_nonneg (Int.mul_nonneg (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 4) (by omega : (0 : Int) ≤ p.v)) (norm_pos z)
    have e4 : 4 * (p.L : Int) ^ 4 * (p.v : Int) * norm2 z = 4 * ((p.L : Int) ^ 4 * (p.v : Int) * norm2 z) := by ac_rfl
    omega
  omega

/-- Exact identity for `e_vec H r i = heavy + light + scalar` from Eq. (2). -/
theorem eq5_decomp (H : Int) (r : Fin p.N) (i : Fin t) :
    e_vec p A idx H r i =
      sumInt (p.v + 2) (fun c => sumInt p.v (fun a =>
        if isNonLight p A c a ∧ H * (p.q : Int) < exc A c a then
          B_arr A (idx i) c a * Y_arr A r c a else 0)) +
      sumInt (p.v + 2) (fun c => sumInt p.v (fun a =>
        if ¬ isNonLight p A c a then
          B_arr A (idx i) c a * Y_arr A r c a else 0)) +
      (2 + ((p.N : Int) - (p.v : Int) * (p.v : Int)) - h_arr A r - h_arr A (idx i)) := by
  unfold e_vec
  -- Use DivCounting.matrix_identity_2 at (r, idx i) + symmetry of P_arr
  have hm2 := matrix_identity_2 A r (idx i)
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
  have hP2 : product (P_TN p A idx) (P_arr A r) i =
      sumInt p.N (fun u => P_arr A r u * P_arr A u (idx i)) := by
    unfold product P_TN
    apply sumInt_congr; intro u
    rw [hPsym (idx i) u, Int.mul_comm]
  rw [hPsym (idx i) r, hP2]
  -- Expand product (A_IH H) (y_IH H r) i as double sum over (c, a)
  have hIH : product (A_IH p A idx H) (y_IH p A H r) i =
      sumInt (p.v + 2) (fun c => sumInt p.v (fun a =>
        if inIH p A H c a then B_arr A (idx i) c a * Y_arr A r c a else 0)) := by
    unfold product
    have hfn : (fun bIdx => A_IH p A idx H i bIdx * y_IH p A H r bIdx) =
        (fun bIdx => (fun c a => if inIH p A H c a then B_arr A (idx i) c a * Y_arr A r c a else 0)
          (blkCol p bIdx) (blkSym p bIdx)) := by
      funext bIdx; unfold A_IH y_IH
      by_cases h : inIH p A H (blkCol p bIdx) (blkSym p bIdx) <;> simp [h]
    rw [hfn]
    exact sumInt_flatten_blk p (fun c a => if inIH p A H c a then B_arr A (idx i) c a * Y_arr A r c a else 0)
  rw [hIH]
  -- Split ∑_{c, a} Y_arr A r c a * B_arr A (idx i) c a into inIH + heavy + light
  have hsplit_all : sumInt (p.v + 2) (fun c => sumInt p.v (fun a => Y_arr A r c a * B_arr A (idx i) c a)) =
      sumInt (p.v + 2) (fun c => sumInt p.v (fun a =>
        if inIH p A H c a then B_arr A (idx i) c a * Y_arr A r c a else 0)) +
      sumInt (p.v + 2) (fun c => sumInt p.v (fun a =>
        if isNonLight p A c a ∧ H * (p.q : Int) < exc A c a then
          B_arr A (idx i) c a * Y_arr A r c a else 0)) +
      sumInt (p.v + 2) (fun c => sumInt p.v (fun a =>
        if ¬ isNonLight p A c a then
          B_arr A (idx i) c a * Y_arr A r c a else 0)) := by
    simp only [← sumInt_add]
    apply sumInt_congr; intro c
    apply sumInt_congr; intro a
    unfold inIH
    by_cases hnl : isNonLight p A c a
    · by_cases hle : exc A c a ≤ H * (p.q : Int)
      · have hgt : ¬ (H * (p.q : Int) < exc A c a) := by omega
        rw [if_pos ⟨hnl, hle⟩, if_neg (fun h => hgt h.2), if_neg (fun h => h hnl), Int.add_zero, Int.add_zero, Int.mul_comm]
      · have hgt : H * (p.q : Int) < exc A c a := by omega
        rw [if_neg (fun h => hle h.2), if_pos ⟨hnl, hgt⟩, if_neg (fun h => h hnl), Int.zero_add, Int.add_zero, Int.mul_comm]
    · rw [if_neg (fun h => hnl h.1), if_neg (fun h => hnl h.1), if_pos hnl, Int.zero_add, Int.zero_add, Int.mul_comm]
  rw [hsplit_all] at hm2
  omega

/-- General squared-norm error bound for `e_vec H r` on `r ∈ G`:
    `H^2 * norm2 (e_vec H r) ≤ 3 * L^8 * v^2 * t + 3 * H^2 * (25 * L^4 * q^4 * t + 4 * L^14 * v^3 / L^2200)`.
    We state two direct integer specializations (`H = L^80` and `H = L^22`) with zero division! -/
theorem eq5_err_bound_general (H : Int) (hH_pos : 0 < H) (r : Fin p.N) (hr : inG p A r) :
    (p.L : Int) ^ 2200 * (H * H * norm2 (e_vec p A idx H r)) ≤
      3 * (p.L : Int) ^ 2200 * ((p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) * (t : Int)) +
      3 * (H * H) * (4 * (p.L : Int) ^ 14 * ((p.v : Int) * (p.v : Int) * (p.v : Int))) +
      3 * (p.L : Int) ^ 2200 * (H * H) * (25 * (p.L : Int) ^ 4 * (p.q : Int) ^ 4 * (t : Int)) := by
  have hLpos : (0 : Int) < p.L := by have := p.L_pos; omega
  have hqpos : (0 : Int) < p.q := by have := p.q_pos; omega
  have hvpos : (0 : Int) < p.v := by have := p.v_pos; omega
  let heavy : Fin t → Int := fun i =>
    sumInt (p.v + 2) (fun c => sumInt p.v (fun a =>
      if isNonLight p A c a ∧ H * (p.q : Int) < exc A c a then
        B_arr A (idx i) c a * Y_arr A r c a else 0))
  let light : Fin t → Int := fun i =>
    sumInt (p.v + 2) (fun c => sumInt p.v (fun a =>
      if ¬ isNonLight p A c a then
        B_arr A (idx i) c a * Y_arr A r c a else 0))
  let scal : Fin t → Int := fun i =>
    2 + ((p.N : Int) - (p.v : Int) * (p.v : Int)) - h_arr A r - h_arr A (idx i)
  -- Bound 1: H^2 * norm2 heavy ≤ L^8 * v^2 * t
  have hHeavy : H * H * norm2 heavy ≤ (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) * (t : Int) := by
    have hpt : ∀ i, 0 ≤ heavy i ∧ H * heavy i ≤ (p.L : Int) ^ 4 * (p.v : Int) := by
      intro i
      constructor
      · apply sumInt_nonneg; intro c; apply sumInt_nonneg; intro a
        split
        · exact Int.mul_nonneg (by unfold B_arr ind; split <;> omega) (Y_nonneg A hcov r c a)
        · exact Int.le_refl 0
      · -- Multiply by q > 0: H * q * heavy i ≤ h_r * h_{idx i} ≤ L^4 q^4 ≤ L^4 q v
        have hqmul : (p.q : Int) * (H * heavy i) ≤ (p.q : Int) * ((p.L : Int) ^ 4 * (p.v : Int)) := by
          have h1 : ∀ c a, H * (p.q : Int) *
              (if isNonLight p A c a ∧ H * (p.q : Int) < exc A c a then
                B_arr A (idx i) c a * Y_arr A r c a else 0) ≤
              h_arr A r * (B_arr A (idx i) c a * exc A c a) := by
            intro c a
            by_cases hcond : isNonLight p A c a ∧ H * (p.q : Int) < exc A c a
            · rw [if_pos hcond]
              have hBnn : 0 ≤ B_arr A (idx i) c a := by unfold B_arr ind; split <;> omega
              have hYle := Y_le_h A hcov r c a
              have hYnn := Y_nonneg A hcov r c a
              have hm1 := Int.mul_le_mul (by omega : H * (p.q : Int) ≤ exc A c a) hYle hYnn (exc_nonneg A hcov c a)
              have hm2 := Int.mul_le_mul_of_nonneg_left hm1 hBnn
              have eL : B_arr A (idx i) c a * (H * (p.q : Int) * Y_arr A r c a) =
                  H * (p.q : Int) * (B_arr A (idx i) c a * Y_arr A r c a) := by ac_rfl
              have eR : B_arr A (idx i) c a * (exc A c a * h_arr A r) =
                  h_arr A r * (B_arr A (idx i) c a * exc A c a) := by ac_rfl
              omega
            · rw [if_neg hcond, Int.mul_zero]
              exact Int.mul_nonneg (h_nonneg A hcov r)
                (Int.mul_nonneg (by unfold B_arr ind; split <;> omega) (exc_nonneg A hcov c a))
          have hsum := sumInt_mono (fun c => sumInt_mono (fun a => h1 c a))
          simp only [sumInt_mul_left] at hsum
          have hhs : sumInt (p.v + 2) (fun c => sumInt p.v (fun a => B_arr A (idx i) c a * exc A c a)) =
              h_arr A (idx i) := by
            unfold h_arr
            exact sumInt_congr (fun c => sum_B_val A (idx i) c (fun a => exc A c a))
          rw [hhs] at hsum
          have hprod : h_arr A r * h_arr A (idx i) ≤
              ((p.L : Int) ^ 2 * (p.q : Int) ^ 2) * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2) :=
            Int.mul_le_mul hr.1.1 (hT i).1.1 (h_nonneg A hcov (idx i))
              (Int.mul_nonneg (int_pow_nonneg (by omega) 2) (int_pow_nonneg (by omega) 2))
          have hq3v : (p.q : Int) ^ 3 ≤ (p.v : Int) := by
            have := p.q3_le_v; rw [← cast_nat_pow]; omega
          have hL4 : ((p.L : Int) ^ 2 * (p.q : Int) ^ 2) * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2) =
              (p.q : Int) * ((p.L : Int) ^ 4 * (p.q : Int) ^ 3) := by
            simp only [Int.pow_succ, int_pow_zero, Int.one_mul]; ac_rfl
          have hq3_mul := Int.mul_le_mul_of_nonneg_left hq3v
            (Int.mul_nonneg (by omega : 0 ≤ (p.q : Int)) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 4))
          have eL : (p.q : Int) * (H * heavy i) = H * (p.q : Int) * heavy i := by ac_rfl
          have eR1 : (p.q : Int) * (p.L : Int) ^ 4 * (p.q : Int) ^ 3 = (p.q : Int) * ((p.L : Int) ^ 4 * (p.q : Int) ^ 3) := by ac_rfl
          have eR2 : (p.q : Int) * (p.L : Int) ^ 4 * (p.v : Int) = (p.q : Int) * ((p.L : Int) ^ 4 * (p.v : Int)) := by ac_rfl
          change H * (p.q : Int) * heavy i ≤ _ at hsum
          omega
        exact Int.le_of_mul_le_mul_left hqmul hqpos
    unfold norm2
    rw [← sumInt_mul_left]
    have hsum : sumInt t (fun i => H * H * sq (heavy i)) ≤
        sumInt t (fun _ => (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int))) := by
      apply sumInt_mono; intro i
      have ⟨hnn, hle⟩ := hpt i
      have hsq := Int.mul_le_mul hle hle (Int.mul_nonneg (by omega : (0 : Int) ≤ H) hnn)
        (Int.mul_nonneg (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 4) (by omega : (0 : Int) ≤ p.v))
      have eL : H * heavy i * (H * heavy i) = H * H * sq (heavy i) := by unfold sq; ac_rfl
      have eR : (p.L : Int) ^ 4 * (p.v : Int) * ((p.L : Int) ^ 4 * (p.v : Int)) =
          (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) := by
        have hp : (p.L : Int) ^ 4 * (p.L : Int) ^ 4 = (p.L : Int) ^ 8 := (int_pow_add (p.L : Int) 4 4).symm
        calc (p.L : Int) ^ 4 * (p.v : Int) * ((p.L : Int) ^ 4 * (p.v : Int))
            = ((p.L : Int) ^ 4 * (p.L : Int) ^ 4) * ((p.v : Int) * (p.v : Int)) := by ac_rfl
          _ = (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) := by rw [hp]
      omega
    rw [sumInt_const] at hsum
    have hc : (t : Int) * ((p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int))) =
        (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) * (t : Int) := by ac_rfl
    omega
  -- Bound 2: L^2200 * norm2 light ≤ 4 * L^14 * v^3 (via BT_op_bound!)
  have hLight : (p.L : Int) ^ 2200 * norm2 light ≤
      4 * (p.L : Int) ^ 14 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by
    let yL : Fin ((p.v + 2) * p.v) → Int := fun bIdx =>
      if ¬ isNonLight p A (blkCol p bIdx) (blkSym p bIdx) then
        Y_arr A r (blkCol p bIdx) (blkSym p bIdx) else 0
    have hlight_eq : light = product (B_T p A idx) yL := by
      funext i
      unfold product
      have hfn : (fun bIdx => B_T p A idx i bIdx * yL bIdx) =
          (fun bIdx => (fun c a => if ¬ isNonLight p A c a then B_arr A (idx i) c a * Y_arr A r c a else 0)
            (blkCol p bIdx) (blkSym p bIdx)) := by
        funext bIdx; dsimp only [yL]; unfold B_T; split <;> simp
      rw [hfn, sumInt_flatten_blk p (fun c a => if ¬ isNonLight p A c a then B_arr A (idx i) c a * Y_arr A r c a else 0)]
    rw [hlight_eq]
    have hop := BT_op_bound p A hcov ht_ub idx hinj hT yL
    have hyL_eq : norm2 yL = Y_sq_cutoff p A (p.q : Int) ((p.L : Int) ^ 2200) r := by
      unfold norm2 Y_sq_cutoff
      have hfn : (fun bIdx => sq (yL bIdx)) =
          (fun bIdx => (fun c a => (if (p.L : Int) ^ 2200 * exc A c a ≤ (p.q : Int) then (1 : Int) else 0) *
            sq (Y_arr A r c a)) (blkCol p bIdx) (blkSym p bIdx)) := by
        funext bIdx; dsimp only [yL]; unfold isNonLight
        by_cases h : (p.q : Int) < (p.L : Int) ^ 2200 * exc A (blkCol p bIdx) (blkSym p bIdx)
        · have h' : ¬ ((p.L : Int) ^ 2200 * exc A (blkCol p bIdx) (blkSym p bIdx) ≤ (p.q : Int)) := by omega
          have hnn : ¬ ¬ ((p.q : Int) < (p.L : Int) ^ 2200 * exc A (blkCol p bIdx) (blkSym p bIdx)) := fun hf => hf h
          rw [if_neg hnn, if_neg h']; simp [sq]
        · have h' : (p.L : Int) ^ 2200 * exc A (blkCol p bIdx) (blkSym p bIdx) ≤ (p.q : Int) := by omega
          rw [if_pos h, if_pos h', Int.one_mul]
      rw [hfn, sumInt_flatten_blk p (fun c a => (if (p.L : Int) ^ 2200 * exc A c a ≤ (p.q : Int) then (1 : Int) else 0) * sq (Y_arr A r c a))]
    rw [hyL_eq] at hop
    have hmul1 := Int.mul_le_mul_of_nonneg_left hop (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 2200)
    have hrY := hr.2.1
    have hmul2 := Int.mul_le_mul_of_nonneg_left hrY
      (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 4) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 4)) (by omega : (0 : Int) ≤ p.v))
    have hp14 : (p.L : Int) ^ 4 * (p.L : Int) ^ 10 = (p.L : Int) ^ 14 := (int_pow_add (p.L : Int) 4 10).symm
    have eL : (p.L : Int) ^ 2200 * (4 * (p.L : Int) ^ 4 * (p.v : Int) * Y_sq_cutoff p A (p.q : Int) ((p.L : Int) ^ 2200) r) =
        4 * (p.L : Int) ^ 4 * (p.v : Int) * ((p.L : Int) ^ 2200 * Y_sq_cutoff p A (p.q : Int) ((p.L : Int) ^ 2200) r) := by
      generalize (p.L : Int) ^ 2200 = L22; ac_rfl
    have eR : 4 * (p.L : Int) ^ 4 * (p.v : Int) * ((p.L : Int) ^ 10 * ((p.v : Int) * (p.v : Int))) =
        4 * (p.L : Int) ^ 14 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by
      rw [← hp14]; ac_rfl
    omega
  -- Bound 3: norm2 scal ≤ 25 * L^4 * q^4 * t
  have hScal : norm2 scal ≤ 25 * (p.L : Int) ^ 4 * (p.q : Int) ^ 4 * (t : Int) := by
    have hE_ub : (p.N : Int) - (p.v : Int) * (p.v : Int) ≤ 2 * (p.L : Int) * (p.q : Int) ^ 2 := by
      have h1 := p.E_le_two_L_q2; unfold Params.E at h1
      have hN : (p.N : Int) = (p.v : Int) * (p.v : Int) + (p.E : Int) := by
        have := p.hv_le_N; unfold Params.E; omega
      have hc : ((2 * p.L * p.q ^ 2 : Nat) : Int) = 2 * (p.L : Int) * (p.q : Int) ^ 2 := by
        rw [Int.ofNat_mul, Int.ofNat_mul, cast_nat_pow]; rfl
      omega
    have hEnn : 0 ≤ (p.N : Int) - (p.v : Int) * (p.v : Int) := by
      have := p.hv_le_N
      have : ((p.v * p.v : Nat) : Int) = (p.v : Int) * (p.v : Int) := by simp
      omega
    have hL2q2_ge2 : 2 ≤ (p.L : Int) ^ 2 * (p.q : Int) ^ 2 := by
      have hL1000 : 1000 ≤ (p.L : Int) := by have := p.hL; omega
      have hL2 : 1000 * 1000 ≤ (p.L : Int) ^ 2 := by
        have hp : (p.L : Int) ^ 2 = (p.L : Int) * (p.L : Int) := by simp [Int.pow_succ, int_pow_zero]
        rw [hp]; exact Int.mul_le_mul hL1000 hL1000 (by omega) (by omega)
      have hq2 : 1 ≤ (p.q : Int) ^ 2 := by
        have hp : (p.q : Int) ^ 2 = (p.q : Int) * (p.q : Int) := by simp [Int.pow_succ, int_pow_zero]
        rw [hp]
        have := Int.mul_le_mul (by omega : (1 : Int) ≤ p.q) (by omega : (1 : Int) ≤ p.q) (by omega) (by omega)
        omega
      have := Int.mul_le_mul hL2 hq2 (by omega) (by omega)
      omega
    have hLq2_le : (p.L : Int) * (p.q : Int) ^ 2 ≤ (p.L : Int) ^ 2 * (p.q : Int) ^ 2 := by
      have hL12 : (p.L : Int) ≤ (p.L : Int) ^ 2 := int_le_pow_L p (by decide)
      exact Int.mul_le_mul_of_nonneg_right hL12 (int_pow_nonneg (by omega : (0 : Int) ≤ p.q) 2)
    have hpt : ∀ i, sq (scal i) ≤ 25 * (p.L : Int) ^ 4 * (p.q : Int) ^ 4 := by
      intro i
      have h1 := hr.1.1
      have h2 := (hT i).1.1
      have h3 := h_nonneg A hcov r
      have h4 := h_nonneg A hcov (idx i)
      have hlo : -(5 * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2)) ≤ scal i := by dsimp only [scal]; omega
      have hhi : scal i ≤ 5 * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2) := by
        have e2q : 2 * (p.L : Int) * (p.q : Int) ^ 2 = 2 * ((p.L : Int) * (p.q : Int) ^ 2) := by ac_rfl
        dsimp only [scal]; omega
      have hsq_le : sq (scal i) ≤ sq (5 * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2)) := by
        unfold sq
        by_cases hs : 0 ≤ scal i
        · exact Int.mul_le_mul hhi hhi hs (by omega)
        · have hneg : -scal i ≤ 5 * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2) := by omega
          have hm := Int.mul_le_mul hneg hneg (by omega) (by omega)
          rw [Int.neg_mul_neg] at hm; exact hm
      have eR : sq (5 * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2)) = 25 * (p.L : Int) ^ 4 * (p.q : Int) ^ 4 := by
        unfold sq
        have hpL : (p.L : Int) ^ 2 * (p.L : Int) ^ 2 = (p.L : Int) ^ 4 := (int_pow_add (p.L : Int) 2 2).symm
        have hpq : (p.q : Int) ^ 2 * (p.q : Int) ^ 2 = (p.q : Int) ^ 4 := (int_pow_add (p.q : Int) 2 2).symm
        have h1 : 5 * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2) * (5 * ((p.L : Int) ^ 2 * (p.q : Int) ^ 2)) =
            (5 * 5) * ((p.L : Int) ^ 2 * (p.L : Int) ^ 2) * ((p.q : Int) ^ 2 * (p.q : Int) ^ 2) := by ac_rfl
        rw [h1, hpL, hpq]; rfl
      omega
    unfold norm2
    have hsum := sumInt_mono hpt
    rw [sumInt_const] at hsum
    have hc : (t : Int) * (25 * (p.L : Int) ^ 4 * (p.q : Int) ^ 4) =
        25 * (p.L : Int) ^ 4 * (p.q : Int) ^ 4 * (t : Int) := by ac_rfl
    omega
  -- Combine via sq_sum3_le
  have hnorm3 : norm2 (e_vec p A idx H r) ≤ 3 * (norm2 heavy + norm2 light + norm2 scal) := by
    unfold norm2
    simp only [← sumInt_add, ← sumInt_mul_left]
    apply sumInt_mono; intro i
    rw [eq5_decomp p A idx H r i]
    exact sq_sum3_le (heavy i) (light i) (scal i)
  have hfac_nn : 0 ≤ (p.L : Int) ^ 2200 * (H * H) :=
    Int.mul_nonneg (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 2200) (int_sq_nonneg H)
  have h1 := Int.mul_le_mul_of_nonneg_left hnorm3 hfac_nn
  have hA := Int.mul_le_mul_of_nonneg_left hHeavy (Int.mul_nonneg (by omega : (0 : Int) ≤ 3) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 2200))
  have hB := Int.mul_le_mul_of_nonneg_left hLight (Int.mul_nonneg (by omega : (0 : Int) ≤ 3) (int_sq_nonneg H))
  have hC := Int.mul_le_mul_of_nonneg_left hScal (Int.mul_nonneg (by omega : (0 : Int) ≤ 3) hfac_nn)
  generalize (p.L : Int) ^ 2200 = L22 at h1 hA hB hC ⊢
  rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add] at h1
  have e0 : L22 * (H * H * norm2 (e_vec p A idx H r)) = L22 * (H * H) * norm2 (e_vec p A idx H r) := by ac_rfl
  have e1 : L22 * (H * H) * (3 * norm2 heavy) = 3 * L22 * (H * H * norm2 heavy) := by ac_rfl
  have e2 : L22 * (H * H) * (3 * norm2 light) = 3 * (H * H) * (L22 * norm2 light) := by ac_rfl
  have e3 : L22 * (H * H) * (3 * norm2 scal) = 3 * (L22 * (H * H)) * norm2 scal := by ac_rfl
  have e4 : 3 * (L22 * (H * H)) * (25 * (p.L : Int) ^ 4 * (p.q : Int) ^ 4 * (t : Int)) =
      3 * L22 * (H * H) * (25 * (p.L : Int) ^ 4 * (p.q : Int) ^ 4 * (t : Int)) := by ac_rfl
  omega

/-- Clean specialization of `eq5_err_bound_general` for `H = L^80`:
    `L^148 * norm2 (e_vec (L^80) r) ≤ 4 * v^3` (i.e., `||e|| ≤ 2 L^-74 sqrt(v)`). -/
theorem eq5_err_H80 (r : Fin p.N) (hr : inG p A r) :
    (p.L : Int) ^ 148 * norm2 (e_vec p A idx ((p.L : Int) ^ 80) r) ≤
      4 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by
  have hL : 1000 ≤ (p.L : Int) := by have := p.hL; omega
  have hLpos : (0 : Int) < p.L := by omega
  have hvpos : (0 : Int) < p.v := by have := p.v_pos; omega
  have hqpos : (0 : Int) < p.q := by have := p.q_pos; omega
  have hgen := eq5_err_bound_general p A hcov ht_ub idx hinj hT ((p.L : Int) ^ 80) (int_pow_pos hLpos 80) r hr
  have hH2 : (p.L : Int) ^ 80 * (p.L : Int) ^ 80 = (p.L : Int) ^ 160 := (int_pow_add (p.L : Int) 80 80).symm
  rw [hH2] at hgen
  -- Multiply desired inequality by L^2212 > 0 (since 2200 + 160 = 2360 = 2212 + 148!)
  have hfac_pos : 0 < (p.L : Int) ^ 2212 := int_pow_pos hLpos 2212
  have h2360_1 : (p.L : Int) ^ 2212 * (p.L : Int) ^ 148 = (p.L : Int) ^ 2360 := (int_pow_add (p.L : Int) 2212 148).symm
  have h2360_2 : (p.L : Int) ^ 2200 * (p.L : Int) ^ 160 = (p.L : Int) ^ 2360 := (int_pow_add (p.L : Int) 2200 160).symm
  -- Bound the 3 terms of hgen by 3 * L^2212 * v^3, 1/2 * L^2212 * v^3, 1/2 * L^2212 * v^3
  -- Term 1: 3 * L^2200 * (L^8 * v^2 * t) ≤ 3 * L^2212 * v^3 (since t ≤ L^4 v and 2200 + 8 + 4 = 2212!)
  have hT1 : 3 * (p.L : Int) ^ 2200 * ((p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) * (t : Int)) ≤
      3 * (p.L : Int) ^ 2212 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by
    have hm := Int.mul_le_mul_of_nonneg_left ht_ub
      (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 3) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 2200))
        (Int.mul_nonneg (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 8) (int_sq_nonneg (p.v : Int))))
    have hp : (p.L : Int) ^ 2200 * (p.L : Int) ^ 8 * (p.L : Int) ^ 4 = (p.L : Int) ^ 2212 := by
      rw [← int_pow_add, ← int_pow_add]
    generalize _hL22 : (p.L : Int) ^ 2200 = L22 at hm hp ⊢
    generalize hL2212 : (p.L : Int) ^ 2212 = L2212 at hp ⊢
    have eL : 3 * L22 * ((p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) * (t : Int)) =
        3 * L22 * ((p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int))) * (t : Int) := by ac_rfl
    have eR : 3 * L22 * ((p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int))) * ((p.L : Int) ^ 4 * (p.v : Int)) =
        3 * (L22 * (p.L : Int) ^ 8 * (p.L : Int) ^ 4) * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by ac_rfl
    rw [eL]; rw [eR, hp] at hm; exact hm
  -- Term 2: 3 * L^160 * (4 * L^14 * v^3) = 12 * L^174 * v^3 ≤ L^200 * v^3
  have hT2 : 3 * (p.L : Int) ^ 160 * (4 * (p.L : Int) ^ 14 * ((p.v : Int) * (p.v : Int) * (p.v : Int))) ≤
      (p.L : Int) ^ 200 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by
    have h12 : 12 * (p.L : Int) ^ 174 ≤ (p.L : Int) ^ 200 := by
      have hp : (p.L : Int) ^ 200 = (p.L : Int) ^ 26 * (p.L : Int) ^ 174 := int_pow_add (p.L : Int) 26 174
      have hL26 : 12 ≤ (p.L : Int) ^ 26 := Int.le_trans (by omega : 12 ≤ (p.L : Int)) (int_le_pow_L p (by decide))
      rw [hp]; exact Int.mul_le_mul_of_nonneg_right hL26 (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 174)
    have hm := Int.mul_le_mul_of_nonneg_right h12 (Int.mul_nonneg (int_sq_nonneg (p.v : Int)) (by omega : (0 : Int) ≤ p.v))
    have hp174 : (p.L : Int) ^ 160 * (p.L : Int) ^ 14 = (p.L : Int) ^ 174 := (int_pow_add (p.L : Int) 160 14).symm
    generalize _h160 : (p.L : Int) ^ 160 = L160 at hp174 ⊢
    generalize _h14 : (p.L : Int) ^ 14 = L14 at hp174 ⊢
    generalize _h174 : (p.L : Int) ^ 174 = L174 at hp174 hm ⊢
    have eL : 3 * L160 * (4 * L14 * ((p.v : Int) * (p.v : Int) * (p.v : Int))) =
        12 * (L160 * L14) * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by
      have : 3 * L160 * (4 * L14 * ((p.v : Int) * (p.v : Int) * (p.v : Int))) =
          (3 * 4) * (L160 * L14) * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by ac_rfl
      rw [this]; rfl
    rw [eL, hp174]; exact hm
  -- Term 3: 3 * L^2200 * L^160 * (25 * L^4 * q^4 * t) ≤ 75 * L^2368 * q^4 * v ≤ L^200 * v^3
  -- (since v^2 ≥ q^6, so v^2 ≥ q^4 * q^2 ≥ q^4 * L^200000!)
  have hT3 : 3 * (p.L : Int) ^ 2200 * (p.L : Int) ^ 160 * (25 * (p.L : Int) ^ 4 * (p.q : Int) ^ 4 * (t : Int)) ≤
      (p.L : Int) ^ 200 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by
    have hq2_ge : 75 * (p.L : Int) ^ 2368 ≤ (p.q : Int) ^ 2 := by
      have h75 : 75 * (p.L : Int) ^ 2368 ≤ (p.L : Int) ^ 2370 := by
        have hp : (p.L : Int) ^ 2370 = (p.L : Int) ^ 2 * (p.L : Int) ^ 2368 := int_pow_add (p.L : Int) 2 2368
        have hL2 : 75 ≤ (p.L : Int) ^ 2 := by
          have : (p.L : Int) ^ 2 = (p.L : Int) * (p.L : Int) := by simp [Int.pow_succ, int_pow_zero]
          have := Int.mul_le_mul hL hL (by omega) (by omega); omega
        rw [hp]; exact Int.mul_le_mul_of_nonneg_right hL2 (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 2368)
      have hqL : (p.L : Int) ^ 2370 ≤ (p.q : Int) := by
        have h1 := Nat.le_trans (p.L_pow_mono (m := 2370) (n := 100000) (by decide)) p.L100000_le_q
        rw [← cast_nat_pow]; omega
      have hq12 : (p.q : Int) ≤ (p.q : Int) ^ 2 := by
        have hp : (p.q : Int) ^ 2 = (p.q : Int) * (p.q : Int) := by simp [Int.pow_succ, int_pow_zero]
        rw [hp]; have := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ p.q) (by omega : 0 ≤ (p.q : Int)); omega
      omega
    have hq6v2 : (p.q : Int) ^ 2 * (p.q : Int) ^ 4 ≤ (p.v : Int) * (p.v : Int) := by
      have hq3 : (p.q : Int) ^ 3 ≤ (p.v : Int) := by have := p.q3_le_v; rw [← cast_nat_pow]; omega
      have hsq := Int.mul_le_mul hq3 hq3 (int_pow_nonneg (by omega : (0 : Int) ≤ p.q) 3) (by omega : (0 : Int) ≤ p.v)
      have hp : (p.q : Int) ^ 2 * (p.q : Int) ^ 4 = (p.q : Int) ^ 3 * (p.q : Int) ^ 3 := by
        rw [← int_pow_add, ← int_pow_add]
      omega
    have h75_q4 : 75 * (p.L : Int) ^ 2368 * (p.q : Int) ^ 4 ≤ (p.v : Int) * (p.v : Int) :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_right hq2_ge (int_pow_nonneg (by omega : (0 : Int) ≤ p.q) 4)) hq6v2
    have hm_t := Int.mul_le_mul_of_nonneg_left ht_ub
      (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 3) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 2200))
        (Int.mul_nonneg (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 160)
          (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 25) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 4))
            (int_pow_nonneg (by omega : (0 : Int) ≤ p.q) 4))))
    have hp2368 : (p.L : Int) ^ 2200 * (p.L : Int) ^ 160 * (p.L : Int) ^ 4 * (p.L : Int) ^ 4 = (p.L : Int) ^ 2368 := by
      rw [← int_pow_add, ← int_pow_add, ← int_pow_add]
    have h1v3 : 75 * (p.L : Int) ^ 2368 * (p.q : Int) ^ 4 * (p.v : Int) ≤
        (p.L : Int) ^ 200 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by
      have hm1 := Int.mul_le_mul_of_nonneg_right h75_q4 (by omega : 0 ≤ (p.v : Int))
      have hL200 : 1 ≤ (p.L : Int) ^ 200 := by have := p.L_pow_ge_one 200; rw [← cast_nat_pow]; omega
      have hm2 := Int.mul_le_mul_of_nonneg_right hL200 (Int.mul_nonneg (int_sq_nonneg (p.v : Int)) (by omega : (0 : Int) ≤ p.v))
      omega
    generalize _h2200 : (p.L : Int) ^ 2200 = L2200 at hm_t hp2368 ⊢
    generalize _h160 : (p.L : Int) ^ 160 = L160 at hm_t hp2368 ⊢
    generalize h2368 : (p.L : Int) ^ 2368 = L2368 at hp2368 h1v3 ⊢
    have eL : 3 * L2200 * L160 * (25 * (p.L : Int) ^ 4 * (p.q : Int) ^ 4 * (t : Int)) =
        3 * L2200 * (L160 * (25 * (p.L : Int) ^ 4 * (p.q : Int) ^ 4)) * (t : Int) := by ac_rfl
    have eR : 3 * L2200 * (L160 * (25 * (p.L : Int) ^ 4 * (p.q : Int) ^ 4)) * ((p.L : Int) ^ 4 * (p.v : Int)) =
        75 * (L2200 * L160 * (p.L : Int) ^ 4 * (p.L : Int) ^ 4) * (p.q : Int) ^ 4 * (p.v : Int) := by
      have : 3 * L2200 * (L160 * (25 * (p.L : Int) ^ 4 * (p.q : Int) ^ 4)) * ((p.L : Int) ^ 4 * (p.v : Int)) =
          (3 * 25) * (L2200 * L160 * (p.L : Int) ^ 4 * (p.L : Int) ^ 4) * (p.q : Int) ^ 4 * (p.v : Int) := by ac_rfl
      rw [this]; rfl
    rw [eL]; rw [eR, hp2368] at hm_t
    exact Int.le_trans hm_t h1v3
  -- Combine 2 * L^200 ≤ L^2212
  have h2L200 : 2 * (p.L : Int) ^ 200 ≤ (p.L : Int) ^ 2212 := by
    have hp : (p.L : Int) ^ 2212 = (p.L : Int) ^ 2012 * (p.L : Int) ^ 200 := int_pow_add (p.L : Int) 2012 200
    have h2 : 2 ≤ (p.L : Int) ^ 2012 := Int.le_trans (by omega : 2 ≤ (p.L : Int)) (int_le_pow_L p (by decide))
    rw [hp]; exact Int.mul_le_mul_of_nonneg_right h2 (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 200)
  have h2L200v := Int.mul_le_mul_of_nonneg_right h2L200 (Int.mul_nonneg (int_sq_nonneg (p.v : Int)) (by omega : (0 : Int) ≤ p.v))
  have hmul : (p.L : Int) ^ 2212 * ((p.L : Int) ^ 148 * norm2 (e_vec p A idx ((p.L : Int) ^ 80) r)) ≤
      (p.L : Int) ^ 2212 * (4 * ((p.v : Int) * (p.v : Int) * (p.v : Int))) := by
    have eL : (p.L : Int) ^ 2212 * ((p.L : Int) ^ 148 * norm2 (e_vec p A idx ((p.L : Int) ^ 80) r)) =
        (p.L : Int) ^ 2200 * ((p.L : Int) ^ 160 * norm2 (e_vec p A idx ((p.L : Int) ^ 80) r)) := by
      rw [← Int.mul_assoc, h2360_1, ← Int.mul_assoc, h2360_2]
    have eR : (p.L : Int) ^ 2212 * (4 * ((p.v : Int) * (p.v : Int) * (p.v : Int))) =
        3 * (p.L : Int) ^ 2212 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) +
        (p.L : Int) ^ 2212 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by
      generalize (p.L : Int) ^ 2212 = L2212
      have : L2212 * (4 * ((p.v : Int) * (p.v : Int) * (p.v : Int))) =
          (3 + 1) * (L2212 * ((p.v : Int) * (p.v : Int) * (p.v : Int))) := by ac_rfl
      rw [this, Int.add_mul, Int.one_mul]; ac_rfl
    have e200 : 2 * (p.L : Int) ^ 200 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) =
        (p.L : Int) ^ 200 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) +
        (p.L : Int) ^ 200 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by
      generalize (p.L : Int) ^ 200 = L200
      have : (2 : Int) = 1 + 1 := rfl
      rw [this, Int.add_mul, Int.one_mul, Int.add_mul]
    rw [eL, eR]; omega
  exact Int.le_of_mul_le_mul_left hmul hfac_pos

/-- Clean specialization of `eq5_err_bound_general` for `H = L^22` (used in Section 4 Eq. 12):
    `L^32 * norm2 (e_vec (L^22) r) ≤ 4 * v^3`. -/
theorem eq5_err_H22 (r : Fin p.N) (hr : inG p A r) :
    (p.L : Int) ^ 32 * norm2 (e_vec p A idx ((p.L : Int) ^ 22) r) ≤
      4 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by
  have hL : 1000 ≤ (p.L : Int) := by have := p.hL; omega
  have hLpos : (0 : Int) < p.L := by omega
  have hvpos : (0 : Int) < p.v := by have := p.v_pos; omega
  have hqpos : (0 : Int) < p.q := by have := p.q_pos; omega
  have hgen := eq5_err_bound_general p A hcov ht_ub idx hinj hT ((p.L : Int) ^ 22) (int_pow_pos hLpos 22) r hr
  have hH2 : (p.L : Int) ^ 22 * (p.L : Int) ^ 22 = (p.L : Int) ^ 44 := (int_pow_add (p.L : Int) 22 22).symm
  rw [hH2] at hgen
  -- 2200 + 44 = 2244 = 2212 + 32! Same L^2212 factor.
  have hfac_pos : 0 < (p.L : Int) ^ 2212 := int_pow_pos hLpos 2212
  have h2244_1 : (p.L : Int) ^ 2212 * (p.L : Int) ^ 32 = (p.L : Int) ^ 2244 := (int_pow_add (p.L : Int) 2212 32).symm
  have h2244_2 : (p.L : Int) ^ 2200 * (p.L : Int) ^ 44 = (p.L : Int) ^ 2244 := (int_pow_add (p.L : Int) 2200 44).symm
  have hT1 : 3 * (p.L : Int) ^ 2200 * ((p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) * (t : Int)) ≤
      3 * (p.L : Int) ^ 2212 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by
    have hm := Int.mul_le_mul_of_nonneg_left ht_ub
      (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 3) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 2200))
        (Int.mul_nonneg (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 8) (int_sq_nonneg (p.v : Int))))
    have hp : (p.L : Int) ^ 2200 * (p.L : Int) ^ 8 * (p.L : Int) ^ 4 = (p.L : Int) ^ 2212 := by
      rw [← int_pow_add, ← int_pow_add]
    generalize _hL22 : (p.L : Int) ^ 2200 = L22 at hm hp ⊢
    generalize hL2212 : (p.L : Int) ^ 2212 = L2212 at hp ⊢
    have eL : 3 * L22 * ((p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) * (t : Int)) =
        3 * L22 * ((p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int))) * (t : Int) := by ac_rfl
    have eR : 3 * L22 * ((p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int))) * ((p.L : Int) ^ 4 * (p.v : Int)) =
        3 * (L22 * (p.L : Int) ^ 8 * (p.L : Int) ^ 4) * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by ac_rfl
    rw [eL]; rw [eR, hp] at hm; exact hm
  have hT2 : 3 * (p.L : Int) ^ 44 * (4 * (p.L : Int) ^ 14 * ((p.v : Int) * (p.v : Int) * (p.v : Int))) ≤
      (p.L : Int) ^ 200 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by
    have h12 : 12 * (p.L : Int) ^ 58 ≤ (p.L : Int) ^ 200 := by
      have hp : (p.L : Int) ^ 200 = (p.L : Int) ^ 142 * (p.L : Int) ^ 58 := int_pow_add (p.L : Int) 142 58
      have hL142 : 12 ≤ (p.L : Int) ^ 142 := Int.le_trans (by omega : 12 ≤ (p.L : Int)) (int_le_pow_L p (by decide))
      rw [hp]; exact Int.mul_le_mul_of_nonneg_right hL142 (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 58)
    have hm := Int.mul_le_mul_of_nonneg_right h12 (Int.mul_nonneg (int_sq_nonneg (p.v : Int)) (by omega : (0 : Int) ≤ p.v))
    have hp58 : (p.L : Int) ^ 44 * (p.L : Int) ^ 14 = (p.L : Int) ^ 58 := (int_pow_add (p.L : Int) 44 14).symm
    generalize _h44 : (p.L : Int) ^ 44 = L44 at hp58 ⊢
    generalize _h14 : (p.L : Int) ^ 14 = L14 at hp58 ⊢
    generalize _h58 : (p.L : Int) ^ 58 = L58 at hp58 hm ⊢
    have eL : 3 * L44 * (4 * L14 * ((p.v : Int) * (p.v : Int) * (p.v : Int))) =
        12 * (L44 * L14) * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by
      have : 3 * L44 * (4 * L14 * ((p.v : Int) * (p.v : Int) * (p.v : Int))) =
          (3 * 4) * (L44 * L14) * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by ac_rfl
      rw [this]; rfl
    rw [eL, hp58]; exact hm
  have hT3 : 3 * (p.L : Int) ^ 2200 * (p.L : Int) ^ 44 * (25 * (p.L : Int) ^ 4 * (p.q : Int) ^ 4 * (t : Int)) ≤
      (p.L : Int) ^ 200 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by
    have hq2_ge : 75 * (p.L : Int) ^ 2252 ≤ (p.q : Int) ^ 2 := by
      have h75 : 75 * (p.L : Int) ^ 2252 ≤ (p.L : Int) ^ 2254 := by
        have hp : (p.L : Int) ^ 2254 = (p.L : Int) ^ 2 * (p.L : Int) ^ 2252 := int_pow_add (p.L : Int) 2 2252
        have hL2 : 75 ≤ (p.L : Int) ^ 2 := by
          have : (p.L : Int) ^ 2 = (p.L : Int) * (p.L : Int) := by simp [Int.pow_succ, int_pow_zero]
          have := Int.mul_le_mul hL hL (by omega) (by omega); omega
        rw [hp]; exact Int.mul_le_mul_of_nonneg_right hL2 (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 2252)
      have hqL : (p.L : Int) ^ 2254 ≤ (p.q : Int) := by
        have h1 := Nat.le_trans (p.L_pow_mono (m := 2254) (n := 100000) (by decide)) p.L100000_le_q
        rw [← cast_nat_pow]; omega
      have hq12 : (p.q : Int) ≤ (p.q : Int) ^ 2 := by
        have hp : (p.q : Int) ^ 2 = (p.q : Int) * (p.q : Int) := by simp [Int.pow_succ, int_pow_zero]
        rw [hp]; have := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ p.q) (by omega : 0 ≤ (p.q : Int)); omega
      omega
    have hq6v2 : (p.q : Int) ^ 2 * (p.q : Int) ^ 4 ≤ (p.v : Int) * (p.v : Int) := by
      have hq3 : (p.q : Int) ^ 3 ≤ (p.v : Int) := by have := p.q3_le_v; rw [← cast_nat_pow]; omega
      have hsq := Int.mul_le_mul hq3 hq3 (int_pow_nonneg (by omega : (0 : Int) ≤ p.q) 3) (by omega : (0 : Int) ≤ p.v)
      have hp : (p.q : Int) ^ 2 * (p.q : Int) ^ 4 = (p.q : Int) ^ 3 * (p.q : Int) ^ 3 := by
        rw [← int_pow_add, ← int_pow_add]
      omega
    have h75_q4 : 75 * (p.L : Int) ^ 2252 * (p.q : Int) ^ 4 ≤ (p.v : Int) * (p.v : Int) :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_right hq2_ge (int_pow_nonneg (by omega : (0 : Int) ≤ p.q) 4)) hq6v2
    have hm_t := Int.mul_le_mul_of_nonneg_left ht_ub
      (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 3) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 2200))
        (Int.mul_nonneg (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 44)
          (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 25) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 4))
            (int_pow_nonneg (by omega : (0 : Int) ≤ p.q) 4))))
    have hp2252 : (p.L : Int) ^ 2200 * (p.L : Int) ^ 44 * (p.L : Int) ^ 4 * (p.L : Int) ^ 4 = (p.L : Int) ^ 2252 := by
      rw [← int_pow_add, ← int_pow_add, ← int_pow_add]
    have h1v3 : 75 * (p.L : Int) ^ 2252 * (p.q : Int) ^ 4 * (p.v : Int) ≤
        (p.L : Int) ^ 200 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by
      have hm1 := Int.mul_le_mul_of_nonneg_right h75_q4 (by omega : 0 ≤ (p.v : Int))
      have hL200 : 1 ≤ (p.L : Int) ^ 200 := by have := p.L_pow_ge_one 200; rw [← cast_nat_pow]; omega
      have hm2 := Int.mul_le_mul_of_nonneg_right hL200 (Int.mul_nonneg (int_sq_nonneg (p.v : Int)) (by omega : (0 : Int) ≤ p.v))
      omega
    generalize _h2200 : (p.L : Int) ^ 2200 = L2200 at hm_t hp2252 ⊢
    generalize _h44 : (p.L : Int) ^ 44 = L44 at hm_t hp2252 ⊢
    generalize h2252 : (p.L : Int) ^ 2252 = L2252 at hp2252 h1v3 ⊢
    have eL : 3 * L2200 * L44 * (25 * (p.L : Int) ^ 4 * (p.q : Int) ^ 4 * (t : Int)) =
        3 * L2200 * (L44 * (25 * (p.L : Int) ^ 4 * (p.q : Int) ^ 4)) * (t : Int) := by ac_rfl
    have eR : 3 * L2200 * (L44 * (25 * (p.L : Int) ^ 4 * (p.q : Int) ^ 4)) * ((p.L : Int) ^ 4 * (p.v : Int)) =
        75 * (L2200 * L44 * (p.L : Int) ^ 4 * (p.L : Int) ^ 4) * (p.q : Int) ^ 4 * (p.v : Int) := by
      have : 3 * L2200 * (L44 * (25 * (p.L : Int) ^ 4 * (p.q : Int) ^ 4)) * ((p.L : Int) ^ 4 * (p.v : Int)) =
          (3 * 25) * (L2200 * L44 * (p.L : Int) ^ 4 * (p.L : Int) ^ 4) * (p.q : Int) ^ 4 * (p.v : Int) := by ac_rfl
      rw [this]; rfl
    rw [eL]; rw [eR, hp2252] at hm_t
    exact Int.le_trans hm_t h1v3
  have h2L200 : 2 * (p.L : Int) ^ 200 ≤ (p.L : Int) ^ 2212 := by
    have hp : (p.L : Int) ^ 2212 = (p.L : Int) ^ 2012 * (p.L : Int) ^ 200 := int_pow_add (p.L : Int) 2012 200
    have h2 : 2 ≤ (p.L : Int) ^ 2012 := Int.le_trans (by omega : 2 ≤ (p.L : Int)) (int_le_pow_L p (by decide))
    rw [hp]; exact Int.mul_le_mul_of_nonneg_right h2 (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 200)
  have h2L200v := Int.mul_le_mul_of_nonneg_right h2L200 (Int.mul_nonneg (int_sq_nonneg (p.v : Int)) (by omega : (0 : Int) ≤ p.v))
  have hmul : (p.L : Int) ^ 2212 * ((p.L : Int) ^ 32 * norm2 (e_vec p A idx ((p.L : Int) ^ 22) r)) ≤
      (p.L : Int) ^ 2212 * (4 * ((p.v : Int) * (p.v : Int) * (p.v : Int))) := by
    have eL : (p.L : Int) ^ 2212 * ((p.L : Int) ^ 32 * norm2 (e_vec p A idx ((p.L : Int) ^ 22) r)) =
        (p.L : Int) ^ 2200 * ((p.L : Int) ^ 44 * norm2 (e_vec p A idx ((p.L : Int) ^ 22) r)) := by
      rw [← Int.mul_assoc, h2244_1, ← Int.mul_assoc, h2244_2]
    have eR : (p.L : Int) ^ 2212 * (4 * ((p.v : Int) * (p.v : Int) * (p.v : Int))) =
        3 * (p.L : Int) ^ 2212 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) +
        (p.L : Int) ^ 2212 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by
      generalize (p.L : Int) ^ 2212 = L2212
      have : L2212 * (4 * ((p.v : Int) * (p.v : Int) * (p.v : Int))) =
          (3 + 1) * (L2212 * ((p.v : Int) * (p.v : Int) * (p.v : Int))) := by ac_rfl
      rw [this, Int.add_mul, Int.one_mul]; ac_rfl
    have e200 : 2 * (p.L : Int) ^ 200 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) =
        (p.L : Int) ^ 200 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) +
        (p.L : Int) ^ 200 * ((p.v : Int) * (p.v : Int) * (p.v : Int)) := by
      generalize (p.L : Int) ^ 200 = L200
      have : (2 : Int) = 1 + 1 := rfl
      rw [this, Int.add_mul, Int.one_mul, Int.add_mul]
    rw [eL, eR]; omega
  exact Int.le_of_mul_le_mul_left hmul hfac_pos

/-! ## Bounds on `j_TT`, `K_int`, `u_vcopy`, and Entrywise `U u` -/

/-- Non-light incidence on `T` (used here and in Section 3). -/
def A_nonlight : Rect t ((p.v + 2) * p.v) :=
  fun i bIdx =>
    if isNonLight p A (blkCol p bIdx) (blkSym p bIdx) then
      B_arr A (idx i) (blkCol p bIdx) (blkSym p bIdx)
    else 0

theorem j_TT_energy_le :
    rowEnergy (mixed (A_nonlight p A idx) (A_nonlight p A idx)) ≤
      9 * (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) := by
  have hL : 1000 ≤ (p.L : Int) := by have := p.hL; omega
  have _hLpos : (0 : Int) < p.L := by omega
  have hvpos : (0 : Int) < p.v := by have := p.v_pos; omega
  have _hqpos : (0 : Int) < p.q := by have := p.q_pos; omega
  -- Entrywise bound: on i ≠ j, 0 ≤ j_{ij} ≤ 1 + P_sub i j so j_{ij}^2 ≤ 2 + 2 P_sub^2; on i = j, 0 ≤ j_{ii} ≤ M
  have hpt : ∀ i j : Fin t,
      sq (mixed (A_nonlight p A idx) (A_nonlight p A idx) i j) ≤
      (if i = j then sq (p.M : Int) else 2 + 2 * sq (P_sub p A idx i j)) := by
    intro i j
    have hnn : 0 ≤ mixed (A_nonlight p A idx) (A_nonlight p A idx) i j := by
      unfold mixed
      apply sumInt_nonneg; intro bIdx
      unfold A_nonlight B_arr ind
      by_cases h1 : isNonLight p A (blkCol p bIdx) (blkSym p bIdx) <;>
      by_cases h2 : A (idx i) (blkCol p bIdx) = blkSym p bIdx <;>
      by_cases h3 : A (idx j) (blkCol p bIdx) = blkSym p bIdx <;> simp [h1, h2, h3]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl]
      have hdiag : mixed (A_nonlight p A idx) (A_nonlight p A idx) i i ≤ (p.M : Int) := by
        unfold mixed
        have hfn : (fun bIdx => A_nonlight p A idx i bIdx * A_nonlight p A idx i bIdx) =
            (fun bIdx => (fun c a => nonLightInd p A c a * B_arr A (idx i) c a)
              (blkCol p bIdx) (blkSym p bIdx)) := by
          funext bIdx; unfold A_nonlight nonLightInd B_arr ind
          by_cases h1 : isNonLight p A (blkCol p bIdx) (blkSym p bIdx) <;>
          by_cases h2 : A (idx i) (blkCol p bIdx) = blkSym p bIdx <;> simp [h1, h2]
        rw [hfn, sumInt_flatten_blk p (fun c a => nonLightInd p A c a * B_arr A (idx i) c a)]
        have hcol : ∀ c, sumInt p.v (fun a => nonLightInd p A c a * B_arr A (idx i) c a) =
            nonLightInd p A c (A (idx i) c) := by
          intro c
          have hc : (fun a => nonLightInd p A c a * B_arr A (idx i) c a) =
              (fun a => B_arr A (idx i) c a * nonLightInd p A c a) := funext (fun a => Int.mul_comm _ _)
          rw [hc, sum_B_val]
        rw [sumInt_congr hcol]
        exact nonLight_deg_le_M p A hcov (idx i) (hT i)
      exact Int.mul_le_mul hdiag hdiag hnn (by omega)
    · rw [if_neg hij]
      have hne : idx i ≠ idx j := fun h => hij (hinj i j h)
      have hoff : mixed (A_nonlight p A idx) (A_nonlight p A idx) i j ≤ 1 + P_sub p A idx i j := by
        have hm_eq : 1 + P_sub p A idx i j = m_arr A (idx i) (idx j) := by
          unfold P_sub P_arr; rw [if_neg hne]; omega
        rw [hm_eq, m_eq_BBt A (idx i) (idx j), ← sumInt_flatten p.v_pos]
        unfold mixed
        apply sumInt_mono; intro bIdx
        unfold A_nonlight B_arr ind blkCol blkSym
        by_cases h1 : isNonLight p A ⟨bIdx.val / p.v, div_lt_of_lt_mul_right bIdx.isLt⟩ ⟨bIdx.val % p.v, Nat.mod_lt _ p.v_pos⟩ <;>
        by_cases h2 : A (idx i) ⟨bIdx.val / p.v, div_lt_of_lt_mul_right bIdx.isLt⟩ = ⟨bIdx.val % p.v, Nat.mod_lt _ p.v_pos⟩ <;>
        by_cases h3 : A (idx j) ⟨bIdx.val / p.v, div_lt_of_lt_mul_right bIdx.isLt⟩ = ⟨bIdx.val % p.v, Nat.mod_lt _ p.v_pos⟩ <;>
        simp [h1, h2, h3]
      have hsq1 : sq (mixed (A_nonlight p A idx) (A_nonlight p A idx) i j) ≤ sq (1 + P_sub p A idx i j) :=
        Int.mul_le_mul hoff hoff hnn (Int.le_trans hnn hoff)
      have hsq2 : sq (1 + P_sub p A idx i j) ≤ 2 + 2 * sq (P_sub p A idx i j) := by
        unfold sq
        have h := int_sq_nonneg (1 - P_sub p A idx i j)
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at h
        simp only [Int.one_mul, Int.mul_one] at *
        omega
      omega
  have hsum := sumInt_mono (fun i => sumInt_mono (fun j => hpt i j))
  -- Split RHS: ≤ t * M^2 + 2 * t^2 + 2 * rowEnergy P_sub
  have hrhs_le : sumInt t (fun i => sumInt t (fun j =>
      if i = j then sq (p.M : Int) else 2 + 2 * sq (P_sub p A idx i j))) ≤
      (t : Int) * sq (p.M : Int) + 2 * ((t : Int) * (t : Int)) + 2 * rowEnergy (P_sub p A idx) := by
    have hpt2 : ∀ i j : Fin t, (if i = j then sq (p.M : Int) else 2 + 2 * sq (P_sub p A idx i j)) ≤
        (if i = j then sq (p.M : Int) else 0) + 2 + 2 * sq (P_sub p A idx i j) := by
      intro i j; by_cases h : i = j
      · rw [if_pos h, if_pos h]; have := sq_pos (P_sub p A idx i j); omega
      · rw [if_neg h, if_neg h]; omega
    have hs2 := sumInt_mono (fun i => sumInt_mono (fun j => hpt2 i j))
    simp only [sumInt_add, sumInt_const, sumInt_mul_left] at hs2
    have hdiag : sumInt t (fun i => sumInt t (fun j => if i = j then sq (p.M : Int) else 0)) =
        (t : Int) * sq (p.M : Int) := by
      rw [sumInt_congr (fun i => sumInt_delta_sym i (fun _ => sq (p.M : Int))), sumInt_const]
    rw [hdiag] at hs2
    have h2t : (t : Int) * ((t : Int) * 2) = 2 * ((t : Int) * (t : Int)) := by ac_rfl
    change _ ≤ _ + _ + 2 * rowEnergy (P_sub p A idx) at hs2
    omega
  -- Bound each of the 3 pieces: t * M^2 ≤ L^8 v^2, 2 t^2 ≤ 2 L^8 v^2, 2 rowEnergy P_sub ≤ 2 L^8 v^2
  have hP_en : rowEnergy (P_sub p A idx) ≤ (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) := by
    have hr : ∀ i, norm2 (P_sub p A idx i) ≤ (p.L : Int) ^ 4 * (p.v : Int) := fun i =>
      Int.le_trans (sumInt_inj_le idx hinj (fun w => sq (P_arr A (idx i) w)) (fun _ => sq_pos _))
        (P_norm2_on_G0 p A hcov (idx i) (hT i).1)
    have hs := sumInt_mono hr
    rw [sumInt_const] at hs
    have hm := Int.mul_le_mul_of_nonneg_right ht_ub
      (Int.mul_nonneg (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 4) (by omega : (0 : Int) ≤ p.v))
    have hp : (p.L : Int) ^ 4 * (p.v : Int) * ((p.L : Int) ^ 4 * (p.v : Int)) =
        (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) := by
      have h8 := (int_pow_add (p.L : Int) 4 4).symm
      calc (p.L : Int) ^ 4 * (p.v : Int) * ((p.L : Int) ^ 4 * (p.v : Int))
          = ((p.L : Int) ^ 4 * (p.L : Int) ^ 4) * ((p.v : Int) * (p.v : Int)) := by ac_rfl
        _ = (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) := by rw [h8]
    exact Int.le_trans hs (by rw [hp] at hm; exact hm)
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
  have htM2 : (t : Int) * sq (p.M : Int) ≤ (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) := by
    -- t * M^2 ≤ L^4 v * L^4404 q^2 = L^4408 v q^2 ≤ L^8 v^2 since L^4400 ≤ q and q^3 ≤ v.
    have hM_eq : (p.M : Int) = (p.L : Int) ^ 2202 * (p.q : Int) := by
      unfold Params.M; rw [Int.ofNat_mul, cast_nat_pow]
    have hM2_eq : sq (p.M : Int) = (p.L : Int) ^ 4404 * ((p.q : Int) * (p.q : Int)) := by
      unfold sq; rw [hM_eq]
      have hp : (p.L : Int) ^ 2202 * (p.L : Int) ^ 2202 = (p.L : Int) ^ 4404 := (int_pow_add (p.L : Int) 2202 2202).symm
      generalize (p.L : Int) ^ 2202 = L2 at hp ⊢
      calc L2 * (p.q : Int) * (L2 * (p.q : Int)) = (L2 * L2) * ((p.q : Int) * (p.q : Int)) := by ac_rfl
        _ = (p.L : Int) ^ 4404 * ((p.q : Int) * (p.q : Int)) := by rw [hp]
    have hL4400_q : (p.L : Int) ^ 4400 ≤ (p.q : Int) := by
      have h1 := Nat.le_trans (p.L_pow_mono (m := 4400) (n := 100000) (by decide)) p.L100000_le_q
      rw [← cast_nat_pow]; omega
    have hq3v : (p.q : Int) * ((p.q : Int) * (p.q : Int)) ≤ (p.v : Int) := by
      have hq3 : ((p.q ^ 3 : Nat) : Int) ≤ (p.v : Int) := by have := p.q3_le_v; omega
      rw [cast_nat_pow] at hq3
      have hp : (p.q : Int) ^ 3 = (p.q : Int) * ((p.q : Int) * (p.q : Int)) := by
        simp [Int.pow_succ, int_pow_zero]; ac_rfl
      omega
    have hM2_le : (p.L : Int) ^ 4 * sq (p.M : Int) ≤ (p.L : Int) ^ 8 * (p.v : Int) := by
      rw [hM2_eq]
      have hp : (p.L : Int) ^ 4 * (p.L : Int) ^ 4404 = (p.L : Int) ^ 8 * (p.L : Int) ^ 4400 := by
        rw [← int_pow_add, ← int_pow_add]
      have hm1 := Int.mul_le_mul_of_nonneg_right hL4400_q (int_sq_nonneg (p.q : Int))
      have hm2 := Int.mul_le_mul_of_nonneg_left (Int.le_trans hm1 hq3v) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 8)
      generalize _h4404 : (p.L : Int) ^ 4404 = L4404 at hp ⊢
      generalize _h4400 : (p.L : Int) ^ 4400 = L4400 at hp hm2
      calc (p.L : Int) ^ 4 * (L4404 * ((p.q : Int) * (p.q : Int)))
          = ((p.L : Int) ^ 4 * L4404) * ((p.q : Int) * (p.q : Int)) := by ac_rfl
        _ = ((p.L : Int) ^ 8 * L4400) * ((p.q : Int) * (p.q : Int)) := by rw [hp]
        _ = (p.L : Int) ^ 8 * (L4400 * ((p.q : Int) * (p.q : Int))) := by ac_rfl
        _ ≤ (p.L : Int) ^ 8 * (p.v : Int) := hm2
    have hm_t := Int.mul_le_mul_of_nonneg_right ht_ub (sq_pos (p.M : Int))
    have hm_v := Int.mul_le_mul_of_nonneg_left hM2_le (by omega : 0 ≤ (p.v : Int))
    have e1 : (p.L : Int) ^ 4 * (p.v : Int) * sq (p.M : Int) = (p.v : Int) * ((p.L : Int) ^ 4 * sq (p.M : Int)) := by ac_rfl
    have e2 : (p.v : Int) * ((p.L : Int) ^ 8 * (p.v : Int)) = (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) := by ac_rfl
    omega
  change rowEnergy (mixed (A_nonlight p A idx) (A_nonlight p A idx)) ≤ _ at hsum
  have hjnn : 0 ≤ (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) :=
    Int.mul_nonneg (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 8) (int_sq_nonneg (p.v : Int))
  have e9 : 9 * (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) =
      9 * ((p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int))) := by ac_rfl
  omega

/-- Strict upper bound on `K_int = mixed U_big U_big` for `H = L^80`:
    `rowEnergy K_int < L^17 * v^6`. -/
theorem K_int_energy_lt :
    let U_big := U_vcopy (v := p.v) (A_IH p A idx ((p.L : Int) ^ 80)) (P_TN p A idx)
    rowEnergy (mixed U_big U_big) < (p.L : Int) ^ 17 * ((p.v : Int) ^ 6) := by
  intro U_big
  have hL : 1000 ≤ (p.L : Int) := by have := p.hL; omega
  have hLpos : (0 : Int) < p.L := by omega
  have hvpos : (0 : Int) < p.v := by have := p.v_pos; omega
  have hNpos := p.N_pos
  -- Entrywise via DivClasses.v_copy_K + (a + b)^2 ≤ 2 a^2 + 2 b^2
  have hsq2 : ∀ x y : Int, sq (x + y) ≤ 2 * sq x + 2 * sq y := by
    intro x y; unfold sq
    have h := int_sq_nonneg (x - y)
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at h
    have hc : y * x = x * y := Int.mul_comm _ _
    omega
  have hK_split : rowEnergy (mixed U_big U_big) ≤
      2 * ((p.v : Int) ^ 4) * rowEnergy (mixed (A_IH p A idx ((p.L : Int) ^ 80)) (A_IH p A idx ((p.L : Int) ^ 80))) +
      2 * ((p.v : Int) * (p.v : Int)) * rowEnergy (mixed (P_TN p A idx) (P_TN p A idx)) := by
    have hpt : ∀ i j, sq (mixed U_big U_big i j) ≤
        2 * ((p.v : Int) ^ 4) * sq (mixed (A_IH p A idx ((p.L : Int) ^ 80)) (A_IH p A idx ((p.L : Int) ^ 80)) i j) +
        2 * ((p.v : Int) * (p.v : Int)) * sq (mixed (P_TN p A idx) (P_TN p A idx) i j) := by
      intro i j
      rw [v_copy_K hNpos]
      have h := hsq2 (((p.v : Int) * (p.v : Int)) * mixed (A_IH p A idx ((p.L : Int) ^ 80)) (A_IH p A idx ((p.L : Int) ^ 80)) i j)
        ((p.v : Int) * mixed (P_TN p A idx) (P_TN p A idx) i j)
      have e1 : sq (((p.v : Int) * (p.v : Int)) * mixed (A_IH p A idx ((p.L : Int) ^ 80)) (A_IH p A idx ((p.L : Int) ^ 80)) i j) =
          (p.v : Int) ^ 4 * sq (mixed (A_IH p A idx ((p.L : Int) ^ 80)) (A_IH p A idx ((p.L : Int) ^ 80)) i j) := by
        unfold sq; simp only [Int.pow_succ, int_pow_zero, Int.one_mul]; ac_rfl
      have e2 : sq ((p.v : Int) * mixed (P_TN p A idx) (P_TN p A idx) i j) =
          (p.v : Int) * (p.v : Int) * sq (mixed (P_TN p A idx) (P_TN p A idx) i j) := by
        unfold sq; ac_rfl
      rw [e1, e2] at h
      have ea : 2 * ((p.v : Int) ^ 4 * sq (mixed (A_IH p A idx ((p.L : Int) ^ 80)) (A_IH p A idx ((p.L : Int) ^ 80)) i j)) =
          2 * (p.v : Int) ^ 4 * sq (mixed (A_IH p A idx ((p.L : Int) ^ 80)) (A_IH p A idx ((p.L : Int) ^ 80)) i j) := by ac_rfl
      have eb : 2 * ((p.v : Int) * (p.v : Int) * sq (mixed (P_TN p A idx) (P_TN p A idx) i j)) =
          2 * ((p.v : Int) * (p.v : Int)) * sq (mixed (P_TN p A idx) (P_TN p A idx) i j) := by ac_rfl
      omega
    have hs := sumInt_mono (fun i => sumInt_mono (fun j => hpt i j))
    simp only [sumInt_add, sumInt_mul_left] at hs
    exact hs
  -- Bound 1: mixed A_IH A_IH ≤ mixed A_nonlight A_nonlight entrywise (both ≥ 0)
  have hK1 : rowEnergy (mixed (A_IH p A idx ((p.L : Int) ^ 80)) (A_IH p A idx ((p.L : Int) ^ 80))) ≤
      9 * (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) := by
    have hle : rowEnergy (mixed (A_IH p A idx ((p.L : Int) ^ 80)) (A_IH p A idx ((p.L : Int) ^ 80))) ≤
        rowEnergy (mixed (A_nonlight p A idx) (A_nonlight p A idx)) := by
      apply sumInt_mono; intro i; apply sumInt_mono; intro j
      have hnn : 0 ≤ mixed (A_IH p A idx ((p.L : Int) ^ 80)) (A_IH p A idx ((p.L : Int) ^ 80)) i j := by
        unfold mixed; apply sumInt_nonneg; intro bIdx; unfold A_IH B_arr ind
        by_cases h1 : inIH p A ((p.L : Int) ^ 80) (blkCol p bIdx) (blkSym p bIdx) <;>
        by_cases h2 : A (idx i) (blkCol p bIdx) = blkSym p bIdx <;>
        by_cases h3 : A (idx j) (blkCol p bIdx) = blkSym p bIdx <;> simp [h1, h2, h3]
      have hent : mixed (A_IH p A idx ((p.L : Int) ^ 80)) (A_IH p A idx ((p.L : Int) ^ 80)) i j ≤
          mixed (A_nonlight p A idx) (A_nonlight p A idx) i j := by
        unfold mixed; apply sumInt_mono; intro bIdx; unfold A_IH A_nonlight inIH B_arr ind
        by_cases h1 : isNonLight p A (blkCol p bIdx) (blkSym p bIdx) <;>
        by_cases h2 : exc A (blkCol p bIdx) (blkSym p bIdx) ≤ (p.L : Int) ^ 80 * (p.q : Int) <;>
        by_cases h3 : A (idx i) (blkCol p bIdx) = blkSym p bIdx <;>
        by_cases h4 : A (idx j) (blkCol p bIdx) = blkSym p bIdx <;> simp [h1, h2, h3, h4]
      exact Int.mul_le_mul hent hent hnn (Int.le_trans hnn hent)
    exact Int.le_trans hle (j_TT_energy_le p A hcov ht_ub idx hinj hT)
  -- Bound 2: rowEnergy (mixed P_TN P_TN) ≤ L^16 * v^4 (since |(P_TN P_TN^t)_{ij}|^2 ≤ (L^4 v)^2!)
  have hK2 : rowEnergy (mixed (P_TN p A idx) (P_TN p A idx)) ≤ (p.L : Int) ^ 16 * ((p.v : Int) ^ 4) := by
    have hpt : ∀ i j, sq (mixed (P_TN p A idx) (P_TN p A idx) i j) ≤
        (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) := by
      intro i j
      have hc := vec_cauchy (P_TN p A idx i) (P_TN p A idx j)
      have hi := P_norm2_on_G0 p A hcov (idx i) (hT i).1
      have hj := P_norm2_on_G0 p A hcov (idx j) (hT j).1
      have hm := Int.mul_le_mul hi hj (norm_pos _) (Int.mul_nonneg (int_pow_nonneg (by omega) 4) (by omega))
      have hp : (p.L : Int) ^ 4 * (p.v : Int) * ((p.L : Int) ^ 4 * (p.v : Int)) =
          (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) := by
        have h8 := (int_pow_add (p.L : Int) 4 4).symm
        calc (p.L : Int) ^ 4 * (p.v : Int) * ((p.L : Int) ^ 4 * (p.v : Int))
            = ((p.L : Int) ^ 4 * (p.L : Int) ^ 4) * ((p.v : Int) * (p.v : Int)) := by ac_rfl
          _ = (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) := by rw [h8]
      exact Int.le_trans hc (by rw [hp] at hm; exact hm)
    have hs := sumInt_mono (fun i => sumInt_mono (fun j => hpt i j))
    simp only [sumInt_const] at hs
    have ht2 : (t : Int) * (t : Int) ≤ (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) := by
      have hm := Int.mul_le_mul ht_ub ht_ub (by omega) (Int.mul_nonneg (int_pow_nonneg (by omega) 4) (by omega))
      have hp : (p.L : Int) ^ 4 * (p.v : Int) * ((p.L : Int) ^ 4 * (p.v : Int)) =
          (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) := by
        have h8 := (int_pow_add (p.L : Int) 4 4).symm
        calc (p.L : Int) ^ 4 * (p.v : Int) * ((p.L : Int) ^ 4 * (p.v : Int))
            = ((p.L : Int) ^ 4 * (p.L : Int) ^ 4) * ((p.v : Int) * (p.v : Int)) := by ac_rfl
          _ = (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) := by rw [h8]
      omega
    have hm := Int.mul_le_mul_of_nonneg_right ht2
      (Int.mul_nonneg (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 8) (int_sq_nonneg (p.v : Int)))
    have hp16 : (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)) * ((p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int))) =
        (p.L : Int) ^ 16 * ((p.v : Int) ^ 4) := by
      have h16 := (int_pow_add (p.L : Int) 8 8).symm
      have hv4 : (p.v : Int) ^ 4 = ((p.v : Int) * (p.v : Int)) * ((p.v : Int) * (p.v : Int)) := by
        simp [Int.pow_succ, int_pow_zero]; ac_rfl
      rw [hv4, ← h16]; ac_rfl
    have e1 : (t : Int) * ((t : Int) * ((p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int)))) =
        (t : Int) * (t : Int) * ((p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int))) := by ac_rfl
    exact Int.le_trans hs (by rw [e1, ← hp16]; exact hm)
  -- Combine: (18 * L^8 + 2 * L^16) * v^6 < L^17 * v^6
  have hm1 := Int.mul_le_mul_of_nonneg_left hK1
    (Int.mul_nonneg (by omega : (0 : Int) ≤ 2) (int_pow_nonneg (by omega : (0 : Int) ≤ p.v) 4))
  have hm2 := Int.mul_le_mul_of_nonneg_left hK2 (Int.mul_nonneg (by omega : (0 : Int) ≤ 2) (int_sq_nonneg (p.v : Int)))
  have hv6_eq1 : (p.v : Int) ^ 4 * ((p.v : Int) * (p.v : Int)) = (p.v : Int) ^ 6 := by
    have h2 : (p.v : Int) * (p.v : Int) = (p.v : Int) ^ 2 := by simp [Int.pow_succ, int_pow_zero]
    rw [h2, ← int_pow_add]
  have hv6_eq2 : ((p.v : Int) * (p.v : Int)) * (p.v : Int) ^ 4 = (p.v : Int) ^ 6 := by
    rw [Int.mul_comm, hv6_eq1]
  have hL8_16 : (p.L : Int) ^ 8 ≤ (p.L : Int) ^ 16 := int_pow_mono_L p (by decide)
  have h20_lt : 20 * (p.L : Int) ^ 16 < (p.L : Int) ^ 17 := by
    have hp : (p.L : Int) ^ 17 = (p.L : Int) * (p.L : Int) ^ 16 := by
      rw [Int.pow_succ, Int.mul_comm]
    rw [hp]
    exact Int.mul_lt_mul_of_pos_right (by omega : 20 < (p.L : Int)) (int_pow_pos hLpos 16)
  have hstrict := Int.mul_lt_mul_of_pos_right h20_lt (int_pow_pos hvpos 6)
  have h18 := Int.mul_le_mul_of_nonneg_left hL8_16 (by omega : (0 : Int) ≤ 18)
  have h18v := Int.mul_le_mul_of_nonneg_right h18 (int_pow_nonneg (by omega : (0 : Int) ≤ p.v) 6)
  have eA : 2 * (p.v : Int) ^ 4 * (9 * (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int))) =
      18 * (p.L : Int) ^ 8 * (p.v : Int) ^ 6 := by
    have : 2 * (p.v : Int) ^ 4 * (9 * (p.L : Int) ^ 8 * ((p.v : Int) * (p.v : Int))) =
        (2 * 9) * (p.L : Int) ^ 8 * ((p.v : Int) ^ 4 * ((p.v : Int) * (p.v : Int))) := by ac_rfl
    rw [this, hv6_eq1]; rfl
  have eB : 2 * ((p.v : Int) * (p.v : Int)) * ((p.L : Int) ^ 16 * (p.v : Int) ^ 4) =
      2 * (p.L : Int) ^ 16 * (p.v : Int) ^ 6 := by
    have : 2 * ((p.v : Int) * (p.v : Int)) * ((p.L : Int) ^ 16 * (p.v : Int) ^ 4) =
        2 * (p.L : Int) ^ 16 * (((p.v : Int) * (p.v : Int)) * (p.v : Int) ^ 4) := by ac_rfl
    rw [this, hv6_eq2]
  have eC : 20 * (p.L : Int) ^ 16 * (p.v : Int) ^ 6 =
      18 * (p.L : Int) ^ 16 * (p.v : Int) ^ 6 + 2 * (p.L : Int) ^ 16 * (p.v : Int) ^ 6 := by
    have : (20 : Int) = 18 + 2 := rfl
    rw [this, Int.add_mul, Int.add_mul]
  omega

/-- Norm bound on `u_big = u_vcopy (y_IH (L^80) r) (P_arr A r)`: `norm2 u_big ≤ 4 * L^90 * v^2`. -/
theorem u_vcopy_norm2_le (r : Fin p.N) (hr : inG p A r) :
    norm2 (u_vcopy (v := p.v) (y_IH p A ((p.L : Int) ^ 80) r) (P_arr A r)) ≤
      4 * (p.L : Int) ^ 90 * ((p.v : Int) * (p.v : Int)) := by
  have hLpos : (0 : Int) < p.L := by have := p.L_pos; omega
  have hvpos : (0 : Int) < p.v := by have := p.v_pos; omega
  rw [v_copy_norm2_u p.N_pos]
  -- norm2 y_IH ≤ Y_sq_cutoff(L^80 q, 1, r) ≤ L^90 * v^2
  have hy_le : norm2 (y_IH p A ((p.L : Int) ^ 80) r) ≤
      (p.L : Int) ^ 90 * ((p.v : Int) * (p.v : Int)) := by
    have h1 : norm2 (y_IH p A ((p.L : Int) ^ 80) r) ≤
        Y_sq_cutoff p A ((p.L : Int) ^ 80 * (p.q : Int)) 1 r := by
      unfold norm2 Y_sq_cutoff
      have hfn : (fun bIdx => sq (y_IH p A ((p.L : Int) ^ 80) r bIdx)) =
          (fun bIdx => (fun c a => if inIH p A ((p.L : Int) ^ 80) c a then sq (Y_arr A r c a) else 0)
            (blkCol p bIdx) (blkSym p bIdx)) := by
        funext bIdx; unfold y_IH
        by_cases h : inIH p A ((p.L : Int) ^ 80) (blkCol p bIdx) (blkSym p bIdx) <;> simp [h, sq]
      rw [hfn, sumInt_flatten_blk p (fun c a => if inIH p A ((p.L : Int) ^ 80) c a then sq (Y_arr A r c a) else 0)]
      apply sumInt_mono; intro c; apply sumInt_mono; intro a
      unfold inIH
      by_cases h : isNonLight p A c a ∧ exc A c a ≤ (p.L : Int) ^ 80 * (p.q : Int)
      · have hle : 1 * exc A c a ≤ (p.L : Int) ^ 80 * (p.q : Int) := by rw [Int.one_mul]; exact h.2
        rw [if_pos h, if_pos hle, Int.one_mul]; exact Int.le_refl _
      · rw [if_neg h]; split
        · rw [Int.one_mul]; exact sq_pos _
        · rw [Int.zero_mul]; exact Int.le_refl 0
    exact Int.le_trans h1 hr.2.2.2
  have hp_le : (p.v : Int) * norm2 (P_arr A r) ≤ (p.L : Int) ^ 90 * ((p.v : Int) * (p.v : Int)) := by
    have h1 := Int.mul_le_mul_of_nonneg_left (P_norm2_on_G0 p A hcov r hr.1) (by omega : 0 ≤ (p.v : Int))
    have hL4_90 : (p.L : Int) ^ 4 ≤ (p.L : Int) ^ 90 := int_pow_mono_L p (by decide)
    have h2 := Int.mul_le_mul_of_nonneg_right hL4_90 (int_sq_nonneg (p.v : Int))
    have e1 : (p.v : Int) * ((p.L : Int) ^ 4 * (p.v : Int)) = (p.L : Int) ^ 4 * ((p.v : Int) * (p.v : Int)) := by ac_rfl
    omega
  have hnn := Int.mul_nonneg (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 90) (int_sq_nonneg (p.v : Int))
  generalize (p.L : Int) ^ 90 = L90 at hy_le hp_le hnn ⊢
  have e4 : 4 * L90 * ((p.v : Int) * (p.v : Int)) = 4 * (L90 * ((p.v : Int) * (p.v : Int))) := by ac_rfl
  omega

/-- Entrywise upper bound on `product U_big u_big i ≤ L^2205 * v^2`. -/
theorem u_vcopy_entry_le (r : Fin p.N) (hr : inG p A r) (i : Fin t) :
    let U_big := U_vcopy (v := p.v) (A_IH p A idx ((p.L : Int) ^ 80)) (P_TN p A idx)
    let u_big := u_vcopy (v := p.v) (y_IH p A ((p.L : Int) ^ 80) r) (P_arr A r)
    product U_big u_big i ≤ (p.L : Int) ^ 2205 * ((p.v : Int) * (p.v : Int)) := by
  intro U_big u_big
  have hL : 1000 ≤ (p.L : Int) := by have := p.hL; omega
  have hLpos : (0 : Int) < p.L := by omega
  have hvpos : (0 : Int) < p.v := by have := p.v_pos; omega
  have hqpos : (0 : Int) < p.q := by have := p.q_pos; omega
  rw [v_copy_Uu p.N_pos]
  -- Part 1: product A_IH y_IH i ≤ M * h_r ≤ L^2204 * v
  have h1 : product (A_IH p A idx ((p.L : Int) ^ 80)) (y_IH p A ((p.L : Int) ^ 80) r) i ≤
      (p.L : Int) ^ 2204 * (p.v : Int) := by
    unfold product
    have hpt : ∀ bIdx, A_IH p A idx ((p.L : Int) ^ 80) i bIdx * y_IH p A ((p.L : Int) ^ 80) r bIdx ≤
        h_arr A r * A_nonlight p A idx i bIdx := by
      intro bIdx; unfold A_IH y_IH A_nonlight inIH B_arr ind
      by_cases h1 : isNonLight p A (blkCol p bIdx) (blkSym p bIdx) <;>
      by_cases h2 : exc A (blkCol p bIdx) (blkSym p bIdx) ≤ (p.L : Int) ^ 80 * (p.q : Int) <;>
      by_cases h3 : A (idx i) (blkCol p bIdx) = blkSym p bIdx
      · simp only [h1, h2, h3, and_self, ↓reduceIte, Int.one_mul, Int.mul_one]
        exact Y_le_h A hcov r (blkCol p bIdx) (blkSym p bIdx)
      · simp [h1, h2, h3]
      · simp only [h1, h2, h3, and_false, ↓reduceIte, Int.zero_mul, Int.mul_one]
        exact h_nonneg A hcov r
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
    have hs := sumInt_mono hpt
    rw [sumInt_mul_left] at hs
    have hdeg : sumInt ((p.v + 2) * p.v) (fun bIdx => A_nonlight p A idx i bIdx) ≤ (p.M : Int) := by
      have hfn : (fun bIdx => A_nonlight p A idx i bIdx) =
          (fun bIdx => (fun c a => B_arr A (idx i) c a * nonLightInd p A c a) (blkCol p bIdx) (blkSym p bIdx)) := by
        funext bIdx; unfold A_nonlight nonLightInd B_arr ind
        by_cases h1 : isNonLight p A (blkCol p bIdx) (blkSym p bIdx) <;>
        by_cases h2 : A (idx i) (blkCol p bIdx) = blkSym p bIdx <;> simp [h1, h2]
      rw [hfn, sumInt_flatten_blk p (fun c a => B_arr A (idx i) c a * nonLightInd p A c a)]
      rw [sumInt_congr (fun c => sum_B_val A (idx i) c (fun a => nonLightInd p A c a))]
      exact nonLight_deg_le_M p A hcov (idx i) (hT i)
    have hm1 := Int.mul_le_mul hr.1.1 hdeg (by
      apply sumInt_nonneg; intro bIdx; unfold A_nonlight B_arr ind
      by_cases h1 : isNonLight p A (blkCol p bIdx) (blkSym p bIdx) <;>
      by_cases h2 : A (idx i) (blkCol p bIdx) = blkSym p bIdx <;> simp [h1, h2])
      (Int.mul_nonneg (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 2) (int_pow_nonneg (by omega : (0 : Int) ≤ p.q) 2))
    have hM_eq : (p.M : Int) = (p.L : Int) ^ 2202 * (p.q : Int) := by
      unfold Params.M; rw [Int.ofNat_mul, cast_nat_pow]
    have hq3v : (p.q : Int) ^ 3 ≤ (p.v : Int) := by have := p.q3_le_v; rw [← cast_nat_pow]; omega
    have hprod_eq : (p.L : Int) ^ 2 * (p.q : Int) ^ 2 * (p.M : Int) = (p.L : Int) ^ 2204 * (p.q : Int) ^ 3 := by
      rw [hM_eq]
      have hpL : (p.L : Int) ^ 2 * (p.L : Int) ^ 2202 = (p.L : Int) ^ 2204 := (int_pow_add (p.L : Int) 2 2202).symm
      have hpq : (p.q : Int) ^ 2 * (p.q : Int) = (p.q : Int) ^ 3 := (Int.pow_succ (p.q : Int) 2).symm
      generalize (p.L : Int) ^ 2202 = L2 at hpL ⊢
      calc (p.L : Int) ^ 2 * (p.q : Int) ^ 2 * (L2 * (p.q : Int))
          = ((p.L : Int) ^ 2 * L2) * ((p.q : Int) ^ 2 * (p.q : Int)) := by ac_rfl
        _ = (p.L : Int) ^ 2204 * (p.q : Int) ^ 3 := by rw [hpL, hpq]
    have hm2 := Int.mul_le_mul_of_nonneg_left hq3v (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 2204)
    rw [hprod_eq] at hm1
    exact Int.le_trans hs (Int.le_trans hm1 hm2)
  -- Part 2: -product P_TN (P_arr A r) i ≤ L^4 * v (by Cauchy)
  have h2 : -(product (P_TN p A idx) (P_arr A r) i) ≤ (p.L : Int) ^ 4 * (p.v : Int) := by
    have hc := vec_cauchy (P_TN p A idx i) (P_arr A r)
    have h1 := P_norm2_on_G0 p A hcov (idx i) (hT i).1
    have h2 := P_norm2_on_G0 p A hcov r hr.1
    have hsq := Int.le_trans hc (Int.mul_le_mul h1 h2 (norm_pos _)
      (Int.mul_nonneg (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 4) (by omega : (0 : Int) ≤ p.v)))
    change sq (product (P_TN p A idx) (P_arr A r) i) ≤ _ at hsq
    by_cases hle : -(product (P_TN p A idx) (P_arr A r) i) ≤ (p.L : Int) ^ 4 * (p.v : Int)
    · exact hle
    · exfalso
      have hgt : (p.L : Int) ^ 4 * (p.v : Int) < -(product (P_TN p A idx) (P_arr A r) i) := by omega
      have hpos : 0 < (p.L : Int) ^ 4 * (p.v : Int) := Int.mul_pos (int_pow_pos hLpos 4) hvpos
      have hm1 := Int.mul_lt_mul_of_pos_right hgt hpos
      have hm2 := Int.mul_lt_mul_of_pos_left hgt (by omega : 0 < -(product (P_TN p A idx) (P_arr A r) i))
      have hneg : (-(product (P_TN p A idx) (P_arr A r) i)) * (-(product (P_TN p A idx) (P_arr A r) i)) =
          sq (product (P_TN p A idx) (P_arr A r) i) := Int.neg_mul_neg _ _
      omega
  -- Combine: (L^2204 + L^4) * v ≤ L^2205 * v, then multiply by v
  have hsum : product (A_IH p A idx ((p.L : Int) ^ 80)) (y_IH p A ((p.L : Int) ^ 80) r) i -
      product (P_TN p A idx) (P_arr A r) i ≤ (p.L : Int) ^ 2205 * (p.v : Int) := by
    have hL4_2204 : (p.L : Int) ^ 4 ≤ (p.L : Int) ^ 2204 := int_pow_mono_L p (by decide)
    have h2_2205 : 2 * (p.L : Int) ^ 2204 ≤ (p.L : Int) ^ 2205 := by
      have hp : (p.L : Int) ^ 2205 = (p.L : Int) * (p.L : Int) ^ 2204 := by rw [Int.pow_succ, Int.mul_comm]
      rw [hp]; exact Int.mul_le_mul_of_nonneg_right (by omega) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 2204)
    have hm1 := Int.mul_le_mul_of_nonneg_right hL4_2204 (by omega : 0 ≤ (p.v : Int))
    have hm2 := Int.mul_le_mul_of_nonneg_right h2_2205 (by omega : 0 ≤ (p.v : Int))
    generalize (p.L : Int) ^ 2204 = L2204 at h1 hm1 hm2 ⊢
    have e2 : 2 * L2204 * (p.v : Int) = L2204 * (p.v : Int) + L2204 * (p.v : Int) := by
      have : (2 : Int) = 1 + 1 := rfl; rw [this, Int.add_mul, Int.one_mul, Int.add_mul]
    omega
  have hm := Int.mul_le_mul_of_nonneg_left hsum (by omega : 0 ≤ (p.v : Int))
  rw [Int.mul_sub] at hm
  generalize (p.L : Int) ^ 2205 = L2205 at hm ⊢
  have eR : (p.v : Int) * (L2205 * (p.v : Int)) = L2205 * ((p.v : Int) * (p.v : Int)) := by ac_rfl
  omega

/-! ## One-Step Refinement Potential Gain & Constructive Partition Lemma (Eq. 6) -/

/-- One refinement step: if Eq. (6) fails for `lbl` (`∀ i, lbl i < B`), we produce
    `lbl'` with `∀ i, lbl' i < B * L^2206` whose projected `K_int` energy increases by
    at least `v^6 / L^464` (written without division). -/
theorem refinement_step (B : Nat) (lbl : Fin t → Nat) (hlbl : ∀ i, lbl i < B)
    (hfail : sq (classMult lbl) * ((p.v : Int) * (p.v : Int)) <
      (p.L : Int) ^ 136 * rowEnergy (rows (complement (classMult lbl) (Q_of_lbl lbl)) (P_sub p A idx))) :
    let U_big := U_vcopy (v := p.v) (A_IH p A idx ((p.L : Int) ^ 80)) (P_TN p A idx)
    let K_int := mixed U_big U_big
    let n1 := classMult lbl
    ∃ lbl' : Fin t → Nat,
      (∀ i, lbl' i < B * p.L ^ 2206) ∧
      let n2 := classMult lbl'
      sq n1 * sq n2 * ((p.v : Int) ^ 6) +
        (p.L : Int) ^ 464 * (sq n2 * rowEnergy (rows (Q_of_lbl lbl) K_int)) ≤
      (p.L : Int) ^ 464 * (sq n1 * rowEnergy (rows (Q_of_lbl lbl') K_int)) := by
  intro U_big K_int n1
  have hL : 1000 ≤ (p.L : Int) := by have := p.hL; omega
  have hLpos : (0 : Int) < p.L := by omega
  have hvpos : (0 : Int) < p.v := by have := p.v_pos; omega
  have _hn1_pos : 0 < n1 := classMult_pos lbl
  -- Step 1: Pigeonhole finds a column r0 : Fin t with sq n1 * v < L^140 * norm2 (R (P_sub · r0))
  have hcol_ex : ∃ r0 : Fin t,
      sq n1 * (p.v : Int) <
        (p.L : Int) ^ 140 * norm2 (act (complement n1 (Q_of_lbl lbl)) (P_sub p A idx r0)) := by
    have hL140 : (t : Int) * (sq n1 * (p.v : Int)) <
        sumInt t (fun r0 => (p.L : Int) ^ 140 * norm2 (act (complement n1 (Q_of_lbl lbl)) (P_sub p A idx r0))) := by
      rw [sumInt_mul_left]
      have hm1 := Int.mul_le_mul_of_nonneg_right ht_ub (Int.mul_nonneg (sq_pos n1) (by omega : 0 ≤ (p.v : Int)))
      have hm2 := Int.mul_lt_mul_of_pos_left hfail (int_pow_pos hLpos 4)
      have hp : (p.L : Int) ^ 4 * (p.L : Int) ^ 136 = (p.L : Int) ^ 140 := (int_pow_add (p.L : Int) 4 136).symm
      generalize (p.L : Int) ^ 136 = L136 at hfail hm2 hp
      generalize (p.L : Int) ^ 140 = L140 at hp ⊢
      have e1 : (p.L : Int) ^ 4 * (p.v : Int) * (sq n1 * (p.v : Int)) =
          (p.L : Int) ^ 4 * (sq n1 * ((p.v : Int) * (p.v : Int))) := by ac_rfl
      have e2 : (p.L : Int) ^ 4 * (L136 * rowEnergy (rows (complement n1 (Q_of_lbl lbl)) (P_sub p A idx))) =
          L140 * rowEnergy (rows (complement n1 (Q_of_lbl lbl)) (P_sub p A idx)) := by
        rw [← hp]; ac_rfl
      change (p.L : Int) ^ 4 * (sq n1 * ((p.v : Int) * (p.v : Int))) <
          (p.L : Int) ^ 4 * (L136 * rowEnergy (rows (complement n1 (Q_of_lbl lbl)) (P_sub p A idx))) at hm2
      change _ < L140 * rowEnergy (rows (complement n1 (Q_of_lbl lbl)) (P_sub p A idx))
      omega
    exact exists_gt_of_sum_gt _ _ hL140
  rcases hcol_ex with ⟨r0, hr0⟩
  -- Step 2: Refine lbl by clipped column z i = P_sub r0 i = P_arr A (idx i) (idx r0)
  let C_int : Int := (p.L : Int) ^ 2205
  let z : Fin t → Int := fun i => P_sub p A idx r0 i
  have hz_ge : ∀ i, -1 ≤ z i := by
    intro i; dsimp only [z]; unfold P_sub P_arr m_arr
    by_cases h : idx r0 = idx i
    · have hmn : sumInt (p.v + 2) (fun c => ind (A (idx r0) c = A (idx i) c)) = ((p.v + 2 : Nat) : Int) := by
        have h1 : (fun c => ind (A (idx i) c = A (idx i) c)) = fun _ => 1 :=
          funext (fun c => by unfold ind; simp)
        rw [h, h1, sumInt_const, Int.mul_one]
      rw [if_pos h, hmn]; omega
    · rw [if_neg h, Int.sub_zero]
      have hnn : 0 ≤ sumInt (p.v + 2) (fun c => ind (A (idx r0) c = A (idx i) c)) :=
        sumInt_nonneg (fun c => by unfold ind; split <;> omega)
      omega
  let g : Fin t → Nat := fun i => Int.toNat (clipUpper C_int (z i) + 1)
  have hg_lt : ∀ i, g i < p.L ^ 2206 := by
    intro i
    have hge := hz_ge i
    have hCpos : 0 ≤ C_int := int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 2205
    have hclip_le : clipUpper C_int (z i) ≤ C_int := by unfold clipUpper; split <;> omega
    have hclip_ge : -1 ≤ clipUpper C_int (z i) := by unfold clipUpper; split <;> omega
    have htoNat : (g i : Int) = clipUpper C_int (z i) + 1 := Int.toNat_of_nonneg (by omega)
    have h2206 : C_int + 2 ≤ (p.L : Int) ^ 2206 := by
      have hp : (p.L : Int) ^ 2206 = (p.L : Int) * (p.L : Int) ^ 2205 := by rw [Int.pow_succ, Int.mul_comm]
      have h1 : 1 ≤ (p.L : Int) ^ 2205 := by have := p.L_pow_ge_one 2205; rw [← cast_nat_pow]; omega
      have h2 := Int.mul_le_mul_of_nonneg_right (by omega : 3 ≤ (p.L : Int)) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 2205)
      change (p.L : Int) ^ 2205 + 2 ≤ _
      rw [hp]
      generalize (p.L : Int) ^ 2205 = L2205 at h1 h2 ⊢
      omega
    have hcast : ((p.L ^ 2206 : Nat) : Int) = (p.L : Int) ^ 2206 := cast_nat_pow p.L 2206
    omega
  let S : Nat := p.L ^ 2206
  let lbl' : Fin t → Nat := fun i => lbl i * S + g i
  have hlbl'_lt : ∀ i, lbl' i < B * S := by
    intro i
    have h1 := hlbl i
    have h2 := hg_lt i
    have hmul : (lbl i + 1) * S ≤ B * S := Nat.mul_le_mul_right S h1
    rw [Nat.add_mul, Nat.one_mul] at hmul
    dsimp only [lbl', S] at *; omega
  have href : ∀ i j, lbl' i = lbl' j → lbl i = lbl j := by
    intro i j heq
    have h1 := hg_lt i
    have h2 := hg_lt j
    have hdiv : lbl' i / S = lbl' j / S := congrArg (· / S) heq
    have hSpos : 0 < S := Nat.pow_pos p.L_pos
    have d1 : (lbl i * S + g i) / S = lbl i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hSpos, Nat.div_eq_of_lt h1, Nat.zero_add]
    have d2 : (lbl j * S + g j) / S = lbl j := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hSpos, Nat.div_eq_of_lt h2, Nat.zero_add]
    exact d1.symm.trans (hdiv.trans d2)
  have hconst_clip : ∀ i j, lbl' i = lbl' j → clipUpper C_int (z i) = clipUpper C_int (z j) := by
    intro i j heq
    have h1 := href i j heq
    have hg_eq : g i = g j := by
      change lbl i * S + g i = lbl j * S + g j at heq
      rw [h1] at heq; omega
    have hge_i := hz_ge i; have hge_j := hz_ge j
    have hCpos : 0 ≤ C_int := int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 2205
    have hci : -1 ≤ clipUpper C_int (z i) := by unfold clipUpper; split <;> omega
    have hcj : -1 ≤ clipUpper C_int (z j) := by unfold clipUpper; split <;> omega
    have e1 : (g i : Int) = clipUpper C_int (z i) + 1 := Int.toNat_of_nonneg (by omega)
    have e2 : (g j : Int) = clipUpper C_int (z j) + 1 := Int.toNat_of_nonneg (by omega)
    omega
  refine ⟨lbl', hlbl'_lt, ?_⟩
  -- Step 3: Set up scaled common-denominator projections P_c, Q_c on n_c = n1 * n2
  let n2 := classMult lbl'
  have hn2_pos : 0 < n2 := classMult_pos lbl'
  have ⟨hnc_pos, hPc, hQc, hrefQ⟩ := refine_classes lbl lbl' href
  let nc := n1 * n2
  let P_c := scaleMat n2 (Q_of_lbl lbl)
  let Q_c := scaleMat n1 (Q_of_lbl lbl')
  -- Define scaled vectors z_v2, uvec, e_v2 with z_v2 i = uvec i + e_v2 i
  let u_big := u_vcopy (v := p.v) (y_IH p A ((p.L : Int) ^ 80) (idx r0)) (P_arr A (idx r0))
  let z_v2 : Fin t → Int := fun i => ((p.v : Int) * (p.v : Int)) * z i
  let uvec : Fin t → Int := product U_big u_big
  let e_v2 : Fin t → Int := fun i => (p.v : Int) * e_vec p A idx ((p.L : Int) ^ 80) (idx r0) i
  have hdec : ∀ i, z_v2 i = uvec i + e_v2 i := by
    intro i
    change ((p.v : Int) * (p.v : Int)) * P_sub p A idx r0 i =
      product U_big u_big i + (p.v : Int) * e_vec p A idx ((p.L : Int) ^ 80) (idx r0) i
    rw [v_copy_Uu p.N_pos]
    unfold e_vec P_sub
    have hPsym : P_arr A (idx r0) (idx i) = P_arr A (idx i) (idx r0) := by
      unfold P_arr m_arr
      have hm : sumInt (p.v + 2) (fun c => ind (A (idx r0) c = A (idx i) c)) =
          sumInt (p.v + 2) (fun c => ind (A (idx i) c = A (idx r0) c)) := by
        apply sumInt_congr; intro c; unfold ind
        by_cases h : A (idx r0) c = A (idx i) c
        · simp [h]
        · have h' : A (idx i) c ≠ A (idx r0) c := fun he => h he.symm; simp [h, h']
      have heq : (if idx r0 = idx i then (p.v : Int) else 0) = (if idx i = idx r0 then (p.v : Int) else 0) := by
        by_cases h : idx r0 = idx i
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (fun he => h he.symm)]
      rw [hm, heq]
    rw [hPsym, Int.mul_sub, Int.mul_sub]
    have e1 : (p.v : Int) * ((p.v : Int) * P_arr A (idx i) (idx r0)) =
        (p.v : Int) * (p.v : Int) * P_arr A (idx i) (idx r0) := by ac_rfl
    omega
  -- Clipping residual bound: ||(nc I - Q_c) z_v2||^2 ≤ nc^2 * ||e_v2||^2
  have hclip_res : norm2 (act (complement nc Q_c) z_v2) ≤ sq nc * norm2 e_v2 := by
    apply clip_residual_le hQc z_v2 uvec e_v2 (C_int * ((p.v : Int) * (p.v : Int))) hdec
    · intro i; exact u_vcopy_entry_le p A hcov idx hT (idx r0) (hT r0) i
    · intro i j hne
      have hlbl_eq : lbl' i = lbl' j := by
        change n1 * Q_of_lbl lbl' i j ≠ 0 at hne
        unfold Q_of_lbl at hne
        by_cases h : lbl' i = lbl' j
        · exact h
        · simp [h] at hne
      have hc_eq := hconst_clip i j hlbl_eq
      -- Show clipUpper (C_int * v^2) (v^2 * x) = v^2 * clipUpper C_int x
      have hscale_clip : ∀ x : Int, clipUpper (C_int * ((p.v : Int) * (p.v : Int))) (((p.v : Int) * (p.v : Int)) * x) =
          ((p.v : Int) * (p.v : Int)) * clipUpper C_int x := by
        intro x; unfold clipUpper
        have hv2pos : 0 < (p.v : Int) * (p.v : Int) := Int.mul_pos hvpos hvpos
        by_cases hx : x ≤ C_int
        · have hm : (p.v : Int) * (p.v : Int) * x ≤ C_int * ((p.v : Int) * (p.v : Int)) := by
            rw [Int.mul_comm C_int]; exact Int.mul_le_mul_of_nonneg_left hx (by omega)
          rw [if_pos hx, if_pos hm]
        · have hm : ¬ ((p.v : Int) * (p.v : Int) * x ≤ C_int * ((p.v : Int) * (p.v : Int))) := by
            intro hle
            rw [Int.mul_comm C_int] at hle
            have := Int.le_of_mul_le_mul_left hle hv2pos; omega
          rw [if_neg hx, if_neg hm, Int.mul_comm]
      change clipUpper (C_int * ((p.v : Int) * (p.v : Int))) (((p.v : Int) * (p.v : Int)) * z i) =
        clipUpper (C_int * ((p.v : Int) * (p.v : Int))) (((p.v : Int) * (p.v : Int)) * z j)
      rw [hscale_clip (z i), hscale_clip (z j), hc_eq]
  -- Contraction of (Q_c - P_c) on e_v2: ||(Q_c - P_c) e_v2||^2 ≤ nc^2 * ||e_v2||^2
  have hD_e : norm2 (act (diff Q_c P_c) e_v2) ≤ sq nc * norm2 e_v2 := by
    have hnest := nested_norm hPc hQc hrefQ e_v2
    have hsp := split_of_classes nc Q_c hQc.sym hQc.same hQc.sums e_v2
    have h1 := norm_pos (act (complement nc Q_c) e_v2)
    have h2 := norm_pos (act P_c e_v2)
    change norm2 (act (diff Q_c P_c) e_v2) = norm2 (act Q_c e_v2) - norm2 (act P_c e_v2) at hnest
    omega
  -- Lower bound on norm2 (act (complement nc P_c) z_v2): > nc^2 * v^5 / L^140
  have hA_lb : sq nc * ((p.v : Int) ^ 5) < (p.L : Int) ^ 140 * norm2 (act (complement nc P_c) z_v2) := by
    -- act (complement nc P_c) z_v2 i = n2 * v^2 * act (complement n1 Q1) z i
    have hscale_act : ∀ i, act (complement nc P_c) z_v2 i =
        (n2 * ((p.v : Int) * (p.v : Int))) * act (complement n1 (Q_of_lbl lbl)) z i := by
      intro i
      rw [residual, residual]
      have hPact : act P_c z_v2 i = (n2 * ((p.v : Int) * (p.v : Int))) * act (Q_of_lbl lbl) z i := by
        dsimp only [P_c, z_v2]; unfold act scaleMat
        rw [← sumInt_mul_left]
        apply sumInt_congr; intro j; dsimp only; ac_rfl
      rw [hPact, Int.mul_sub]
      change nc * (((p.v : Int) * (p.v : Int)) * z i) - _ = _
      have e1 : nc * (((p.v : Int) * (p.v : Int)) * z i) = n2 * ((p.v : Int) * (p.v : Int)) * (n1 * z i) := by
        change (n1 * n2) * (((p.v : Int) * (p.v : Int)) * z i) = _; ac_rfl
      omega
    have hnorm_eq : norm2 (act (complement nc P_c) z_v2) =
        sq n2 * ((p.v : Int) ^ 4) * norm2 (act (complement n1 (Q_of_lbl lbl)) z) := by
      unfold norm2
      rw [sumInt_congr (fun i => by rw [hscale_act i]), ← sumInt_mul_left]
      apply sumInt_congr; intro i; unfold sq
      have hv4 : (p.v : Int) ^ 4 = ((p.v : Int) * (p.v : Int)) * ((p.v : Int) * (p.v : Int)) := by
        simp [Int.pow_succ, int_pow_zero]; ac_rfl
      rw [hv4]; ac_rfl
    rw [hnorm_eq]
    have hm := Int.mul_lt_mul_of_pos_left hr0 (Int.mul_pos (Int.mul_pos hn2_pos hn2_pos) (int_pow_pos hvpos 4))
    have hv5 : (p.v : Int) ^ 5 = (p.v : Int) ^ 4 * (p.v : Int) := Int.pow_succ (p.v : Int) 4
    have hnc2 : sq nc = sq n1 * sq n2 := by unfold sq; change (n1 * n2) * (n1 * n2) = _; ac_rfl
    generalize (p.L : Int) ^ 140 = L140 at hm ⊢
    have eL : sq nc * (p.v : Int) ^ 5 = n2 * n2 * (p.v : Int) ^ 4 * (sq n1 * (p.v : Int)) := by
      rw [hnc2, hv5]; unfold sq; ac_rfl
    have eR : L140 * (sq n2 * (p.v : Int) ^ 4 * norm2 (act (complement n1 (Q_of_lbl lbl)) z)) =
        n2 * n2 * (p.v : Int) ^ 4 * (L140 * norm2 (act (complement n1 (Q_of_lbl lbl)) (P_sub p A idx r0))) := by
      unfold sq; ac_rfl
    rw [eL, eR]; exact hm
  -- Upper bound on norm2 e_v2: L^148 * norm2 e_v2 ≤ 4 * v^5
  have he_ub : (p.L : Int) ^ 148 * norm2 e_v2 ≤ 4 * ((p.v : Int) ^ 5) := by
    have he_eq : norm2 e_v2 = ((p.v : Int) * (p.v : Int)) * norm2 (e_vec p A idx ((p.L : Int) ^ 80) (idx r0)) := by
      dsimp only [e_v2]; unfold norm2
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro i; unfold sq; dsimp only; ac_rfl
    rw [he_eq]
    have hm := Int.mul_le_mul_of_nonneg_left (eq5_err_H80 p A hcov ht_ub idx hinj hT (idx r0) (hT r0)) (int_sq_nonneg (p.v : Int))
    have hv5 : (p.v : Int) * (p.v : Int) * ((p.v : Int) * (p.v : Int) * (p.v : Int)) = (p.v : Int) ^ 5 := by
      simp [Int.pow_succ, int_pow_zero]; ac_rfl
    generalize (p.L : Int) ^ 148 = L148 at hm ⊢
    have eL : L148 * ((p.v : Int) * (p.v : Int) * norm2 (e_vec p A idx ((p.L : Int) ^ 80) (idx r0))) =
        (p.v : Int) * (p.v : Int) * (L148 * norm2 (e_vec p A idx ((p.L : Int) ^ 80) (idx r0))) := by ac_rfl
    have eR : (p.v : Int) * (p.v : Int) * (4 * ((p.v : Int) * (p.v : Int) * (p.v : Int))) =
        4 * (p.v : Int) ^ 5 := by rw [← hv5]; ac_rfl
    omega
  -- Combine via sq_sum3_244: 4 * ||D_c uvec||^2 ≥ ||(nc I - P_c) z_v2||^2 ≥ nc^2 * v^5 / L^140
  have hB_lb : sq nc * ((p.v : Int) ^ 5) ≤ 4 * (p.L : Int) ^ 140 * norm2 (act (diff Q_c P_c) uvec) := by
    have htri : norm2 (act (complement nc P_c) z_v2) ≤
        2 * norm2 (act (diff Q_c P_c) uvec) +
        4 * norm2 (act (complement nc Q_c) z_v2) +
        4 * norm2 (act (diff Q_c P_c) e_v2) := by
      unfold norm2
      simp only [← sumInt_mul_left, ← sumInt_add]
      apply sumInt_mono; intro i
      rw [diff_decomp_identity nc P_c Q_c z_v2 uvec e_v2 hdec i]
      exact sq_sum3_244 _ _ _
    -- Multiply by L^148: L^148 * A ≤ 2 L^148 B + 8 L^148 * (nc^2 * norm2 e_v2) ≤ 2 L^148 B + 32 nc^2 v^5
    have hL148_nn : 0 ≤ (p.L : Int) ^ 148 := int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 148
    have htri_s := Int.mul_le_mul_of_nonneg_left htri hL148_nn
    have h8e : 8 * (p.L : Int) ^ 148 * (sq nc * norm2 e_v2) ≤ 32 * sq nc * ((p.v : Int) ^ 5) := by
      have hm := Int.mul_le_mul_of_nonneg_left he_ub (Int.mul_nonneg (by omega : (0 : Int) ≤ 8) (sq_pos nc))
      generalize (p.L : Int) ^ 148 = L148 at hm ⊢
      have eL : 8 * L148 * (sq nc * norm2 e_v2) = 8 * sq nc * (L148 * norm2 e_v2) := by ac_rfl
      have eR : 8 * sq nc * (4 * (p.v : Int) ^ 5) = 32 * sq nc * (p.v : Int) ^ 5 := by
        have : 8 * sq nc * (4 * (p.v : Int) ^ 5) = (8 * 4) * sq nc * (p.v : Int) ^ 5 := by ac_rfl
        rw [this]; rfl
      omega
    -- Also L^8 * (nc^2 v^5) ≤ L^148 * A
    have hA_148 : (p.L : Int) ^ 8 * (sq nc * ((p.v : Int) ^ 5)) ≤
        (p.L : Int) ^ 148 * norm2 (act (complement nc P_c) z_v2) := by
      have hm := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hA_lb) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 8)
      have hp : (p.L : Int) ^ 8 * (p.L : Int) ^ 140 = (p.L : Int) ^ 148 := (int_pow_add (p.L : Int) 8 140).symm
      rw [← Int.mul_assoc ((p.L : Int) ^ 8) ((p.L : Int) ^ 140), hp] at hm; exact hm
    -- Since L^8 ≥ 64, (L^8 - 32) ≥ (1/2) L^8, i.e., L^8 * nc^2 v^5 + 64 * nc^2 v^5 ≤ 2 * L^8 * nc^2 v^5
    have hL8_ge : 64 ≤ (p.L : Int) ^ 8 := Int.le_trans (by omega : 64 ≤ (p.L : Int)) (int_le_pow_L p (by decide))
    have h64v := Int.mul_le_mul_of_nonneg_right hL8_ge
      (Int.mul_nonneg (sq_pos nc) (int_pow_nonneg (by omega : (0 : Int) ≤ p.v) 5))
    have hcancel : (p.L : Int) ^ 8 * (sq nc * ((p.v : Int) ^ 5)) ≤
        (p.L : Int) ^ 8 * (4 * (p.L : Int) ^ 140 * norm2 (act (diff Q_c P_c) uvec)) := by
      have hp : (p.L : Int) ^ 8 * (p.L : Int) ^ 140 = (p.L : Int) ^ 148 := (int_pow_add (p.L : Int) 8 140).symm
      have hclip_s := Int.mul_le_mul_of_nonneg_left hclip_res (Int.mul_nonneg (by omega : (0 : Int) ≤ 4) hL148_nn)
      have hDe_s := Int.mul_le_mul_of_nonneg_left hD_e (Int.mul_nonneg (by omega : (0 : Int) ≤ 4) hL148_nn)
      generalize _h148 : (p.L : Int) ^ 148 = L148 at htri_s h8e hA_148 hp hclip_s hDe_s
      generalize h140 : (p.L : Int) ^ 140 = L140 at hp ⊢
      rw [Int.mul_add, Int.mul_add] at htri_s
      have e1 : L148 * (2 * norm2 (act (diff Q_c P_c) uvec)) = 2 * (L148 * norm2 (act (diff Q_c P_c) uvec)) := by ac_rfl
      have e2 : L148 * (4 * norm2 (act (complement nc Q_c) z_v2)) = 4 * L148 * norm2 (act (complement nc Q_c) z_v2) := by ac_rfl
      have e3 : L148 * (4 * norm2 (act (diff Q_c P_c) e_v2)) = 4 * L148 * norm2 (act (diff Q_c P_c) e_v2) := by ac_rfl
      have e4 : 4 * L148 * (sq nc * norm2 e_v2) + 4 * L148 * (sq nc * norm2 e_v2) = 8 * L148 * (sq nc * norm2 e_v2) := by
        have : (8 : Int) = 4 + 4 := rfl; rw [this, Int.add_mul, Int.add_mul]
      have eR : (p.L : Int) ^ 8 * (4 * L140 * norm2 (act (diff Q_c P_c) uvec)) =
          4 * (((p.L : Int) ^ 8 * L140) * norm2 (act (diff Q_c P_c) uvec)) := by ac_rfl
      rw [eR, hp]
      have e64 : 64 * (sq nc * (p.v : Int) ^ 5) = 2 * (32 * sq nc * (p.v : Int) ^ 5) := by
        have : (64 : Int) = 2 * 32 := rfl; rw [this]; ac_rfl
      omega
    exact Int.le_of_mul_le_mul_left hcancel (int_pow_pos hLpos 8)
  -- Step 4: Apply DivAveraging.nested_gain + square hB_lb + u_vcopy_norm2_le.
  have hgain := nested_gain hPc hQc hrefQ U_big u_big
  have hu_bd := u_vcopy_norm2_le p A hcov (t := t) (idx r0) (hT r0)
  have hB_sq : sq (sq nc * ((p.v : Int) ^ 5)) ≤
      sq (4 * (p.L : Int) ^ 140 * norm2 (act (diff Q_c P_c) uvec)) :=
    Int.mul_le_mul hB_lb hB_lb (Int.mul_nonneg (sq_pos nc) (int_pow_nonneg (by omega : (0 : Int) ≤ p.v) 5))
      (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 4) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 140)) (norm_pos _))
  have hu_sq : sq (norm2 u_big) ≤ sq (4 * (p.L : Int) ^ 90 * ((p.v : Int) * (p.v : Int))) :=
    Int.mul_le_mul hu_bd hu_bd (norm_pos u_big)
      (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 4) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 90)) (int_sq_nonneg (p.v : Int)))
  -- Relate rowEnergy (rows Q_c K_int) = sq n1 * rowEnergy (rows (Q_of_lbl lbl') K_int), etc.
  have hscale_en : ∀ (c : Int) (M : Mat t),
      rowEnergy (rows (scaleMat c M) K_int) = sq c * rowEnergy (rows M K_int) := by
    intro c M
    unfold rowEnergy norm2 rows act scaleMat
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro i
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro j
    have hmul_k : (fun k => c * M j k * K_int i k) = fun k => c * (M j k * K_int i k) :=
      funext (fun k => Int.mul_assoc _ _ _)
    rw [hmul_k, sumInt_mul_left]; unfold sq; ac_rfl
  have hE_diff : rowEnergy (rows Q_c K_int) - rowEnergy (rows P_c K_int) =
      sq n1 * rowEnergy (rows (Q_of_lbl lbl') K_int) - sq n2 * rowEnergy (rows (Q_of_lbl lbl) K_int) := by
    change rowEnergy (rows (scaleMat n1 (Q_of_lbl lbl')) K_int) -
        rowEnergy (rows (scaleMat n2 (Q_of_lbl lbl)) K_int) = _
    rw [hscale_en n1 _, hscale_en n2 _]
  have hE_diff_nn : 0 ≤ rowEnergy (rows Q_c K_int) - rowEnergy (rows P_c K_int) := by
    have hall : rowEnergy (rows (diff Q_c P_c) K_int) =
        rowEnergy (rows Q_c K_int) - rowEnergy (rows P_c K_int) := by
      unfold rowEnergy rows
      rw [← sumInt_sub]
      exact sumInt_congr (fun i => nested_norm hPc hQc hrefQ (K_int i))
    rw [← hall]
    exact sumInt_nonneg (fun _ => norm_pos _)
  -- Combine: nc^4 * v^10 ≤ 16 * L^280 * sq (norm2 (D uvec)) ≤ 16 * L^280 * nc^2 * E_diff * 16 * L^180 * v^4
  -- = 256 * L^460 * nc^2 * v^4 * E_diff ≤ L^464 * nc^2 * v^4 * E_diff.
  -- Cancel nc^2 * v^4 > 0.
  have hfac_pos : 0 < sq nc * ((p.v : Int) ^ 4) :=
    Int.mul_pos (Int.mul_pos hnc_pos hnc_pos) (int_pow_pos hvpos 4)
  have h256 : 256 * (p.L : Int) ^ 460 ≤ (p.L : Int) ^ 464 := by
    have hp : (p.L : Int) ^ 464 = (p.L : Int) ^ 4 * (p.L : Int) ^ 460 := int_pow_add (p.L : Int) 4 460
    have hL4 : 256 ≤ (p.L : Int) ^ 4 := Int.le_trans (by omega : 256 ≤ (p.L : Int)) (int_le_pow_L p (by decide))
    rw [hp]; exact Int.mul_le_mul_of_nonneg_right hL4 (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 460)
  have hmul : (sq nc * ((p.v : Int) ^ 4)) * (sq n1 * sq n2 * ((p.v : Int) ^ 6)) ≤
      (sq nc * ((p.v : Int) ^ 4)) * ((p.L : Int) ^ 464 * (rowEnergy (rows Q_c K_int) - rowEnergy (rows P_c K_int))) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hgain
      (Int.mul_nonneg (by omega : (0 : Int) ≤ 16) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 280))
    change 16 * (p.L : Int) ^ 280 * sq (norm2 (act (diff Q_c P_c) uvec)) ≤
      16 * (p.L : Int) ^ 280 * (sq nc * (rowEnergy (rows Q_c K_int) - rowEnergy (rows P_c K_int)) * sq (norm2 u_big)) at h1
    have h2 := Int.mul_le_mul_of_nonneg_left hu_sq
      (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 16) (int_pow_nonneg (by omega : (0 : Int) ≤ p.L) 280))
        (Int.mul_nonneg (sq_pos nc) hE_diff_nn))
    have h3 := Int.mul_le_mul_of_nonneg_right h256
      (Int.mul_nonneg (Int.mul_nonneg (sq_pos nc) (int_pow_nonneg (by omega : (0 : Int) ≤ p.v) 4)) hE_diff_nn)
    have hL280 : (p.L : Int) ^ 140 * (p.L : Int) ^ 140 = (p.L : Int) ^ 280 := (int_pow_add (p.L : Int) 140 140).symm
    have hL180 : (p.L : Int) ^ 90 * (p.L : Int) ^ 90 = (p.L : Int) ^ 180 := (int_pow_add (p.L : Int) 90 90).symm
    have hL460 : (p.L : Int) ^ 280 * (p.L : Int) ^ 180 = (p.L : Int) ^ 460 := (int_pow_add (p.L : Int) 280 180).symm
    have hv10_a : (p.v : Int) ^ 5 * (p.v : Int) ^ 5 = (p.v : Int) ^ 4 * (p.v : Int) ^ 6 := by
      rw [← int_pow_add, ← int_pow_add]
    have hv4_a : ((p.v : Int) * (p.v : Int)) * ((p.v : Int) * (p.v : Int)) = (p.v : Int) ^ 4 := by
      simp [Int.pow_succ, int_pow_zero]; ac_rfl
    have hnc2 : sq nc = sq n1 * sq n2 := by unfold sq; change (n1 * n2) * (n1 * n2) = _; ac_rfl
    generalize _h140 : (p.L : Int) ^ 140 = L140 at hB_sq hL280
    generalize h280 : (p.L : Int) ^ 280 = L280 at h1 h2 hL280 hL460
    generalize h90 : (p.L : Int) ^ 90 = L90 at hu_sq h2 hL180
    generalize h180 : (p.L : Int) ^ 180 = L180 at hL180 hL460
    generalize h460 : (p.L : Int) ^ 460 = L460 at h3 hL460
    generalize h464 : (p.L : Int) ^ 464 = L464 at h3 ⊢
    have eB_L : sq (sq nc * (p.v : Int) ^ 5) = (sq nc * (p.v : Int) ^ 4) * (sq n1 * sq n2 * (p.v : Int) ^ 6) := by
      rw [← hnc2]; unfold sq
      calc nc * nc * (p.v : Int) ^ 5 * (nc * nc * (p.v : Int) ^ 5)
          = (nc * nc) * (nc * nc) * ((p.v : Int) ^ 5 * (p.v : Int) ^ 5) := by ac_rfl
        _ = (nc * nc) * (nc * nc) * ((p.v : Int) ^ 4 * (p.v : Int) ^ 6) := by rw [hv10_a]
        _ = nc * nc * (p.v : Int) ^ 4 * (nc * nc * (p.v : Int) ^ 6) := by ac_rfl
    have eB_R : sq (4 * L140 * norm2 (act (diff Q_c P_c) uvec)) =
        16 * L280 * sq (norm2 (act (diff Q_c P_c) uvec)) := by
      unfold sq
      have : 4 * L140 * norm2 (act (diff Q_c P_c) uvec) * (4 * L140 * norm2 (act (diff Q_c P_c) uvec)) =
          (4 * 4) * (L140 * L140) * (norm2 (act (diff Q_c P_c) uvec) * norm2 (act (diff Q_c P_c) uvec)) := by ac_rfl
      rw [this, hL280]; rfl
    have eu_R : sq (4 * L90 * ((p.v : Int) * (p.v : Int))) = 16 * L180 * (p.v : Int) ^ 4 := by
      unfold sq
      have : 4 * L90 * ((p.v : Int) * (p.v : Int)) * (4 * L90 * ((p.v : Int) * (p.v : Int))) =
          (4 * 4) * (L90 * L90) * (((p.v : Int) * (p.v : Int)) * ((p.v : Int) * (p.v : Int))) := by ac_rfl
      rw [this, hL180, hv4_a]; rfl
    have eMid : 16 * L280 * (sq nc * (rowEnergy (rows Q_c K_int) - rowEnergy (rows P_c K_int)) *
        (16 * L180 * (p.v : Int) ^ 4)) =
        256 * L460 * (sq nc * (p.v : Int) ^ 4 * (rowEnergy (rows Q_c K_int) - rowEnergy (rows P_c K_int))) := by
      have : 16 * L280 * (sq nc * (rowEnergy (rows Q_c K_int) - rowEnergy (rows P_c K_int)) * (16 * L180 * (p.v : Int) ^ 4)) =
          (16 * 16) * (L280 * L180) * (sq nc * (p.v : Int) ^ 4 * (rowEnergy (rows Q_c K_int) - rowEnergy (rows P_c K_int))) := by ac_rfl
      rw [this, hL460]; rfl
    have eFin : L464 * (sq nc * (p.v : Int) ^ 4 * (rowEnergy (rows Q_c K_int) - rowEnergy (rows P_c K_int))) =
        sq nc * (p.v : Int) ^ 4 * (L464 * (rowEnergy (rows Q_c K_int) - rowEnergy (rows P_c K_int))) := by ac_rfl
    have eH1 : 16 * L280 * (sq nc * (rowEnergy (rows Q_c K_int) - rowEnergy (rows P_c K_int)) * sq (norm2 u_big)) =
        16 * L280 * (sq nc * (rowEnergy (rows Q_c K_int) - rowEnergy (rows P_c K_int))) * sq (norm2 u_big) := by ac_rfl
    rw [eB_L, eB_R] at hB_sq
    rw [eu_R] at h2
    rw [eH1] at h1
    have hchain := Int.le_trans hB_sq (Int.le_trans h1 (Int.le_trans h2 (by
      have : 16 * L280 * (sq nc * (rowEnergy (rows Q_c K_int) - rowEnergy (rows P_c K_int))) * (16 * L180 * (p.v : Int) ^ 4) =
          16 * L280 * (sq nc * (rowEnergy (rows Q_c K_int) - rowEnergy (rows P_c K_int)) * (16 * L180 * (p.v : Int) ^ 4)) := by ac_rfl
      rw [this, eMid]; exact h3)))
    rw [eFin] at hchain; exact hchain
  have hdone := Int.le_of_mul_le_mul_left hmul hfac_pos
  rw [hE_diff, Int.mul_sub] at hdone
  change sq n1 * sq n2 * ((p.v : Int) ^ 6) +
    (p.L : Int) ^ 464 * (sq n2 * rowEnergy (rows (Q_of_lbl lbl) K_int)) ≤
    (p.L : Int) ^ 464 * (sq n1 * rowEnergy (rows (Q_of_lbl lbl') K_int))
  omega

/-- **Partition Lemma (Section 2, Eq. 6)**: For any nonempty `T ⊆ G` of size `t ≤ L^4 * v`,
    there exists `lbl : Fin t → Nat` with `∀ i, lbl i < p.r` (at most `r = q^(1/100)` classes)
    and `L^136 * ||(nI - Q) P_T||_F^2 ≤ n^2 * v^2`. -/
theorem exists_good_partition :
    ∃ lbl : Fin t → Nat,
      (∀ i, lbl i < p.r) ∧
      (p.L : Int) ^ 136 * rowEnergy (rows (complement (classMult lbl) (Q_of_lbl lbl)) (P_sub p A idx)) ≤
        sq (classMult lbl) * ((p.v : Int) * (p.v : Int)) := by
  let U_big := U_vcopy (v := p.v) (A_IH p A idx ((p.L : Int) ^ 80)) (P_TN p A idx)
  let K_int := mixed U_big U_big
  -- By induction on s : Nat, either Eq. (6) holds with lbl < (L^2206)^s, or potential ≥ s * v^6 / L^464
  have hind : ∀ s : Nat,
      (∃ lbl : Fin t → Nat, (∀ i, lbl i < (p.L ^ 2206) ^ s) ∧
        (p.L : Int) ^ 136 * rowEnergy (rows (complement (classMult lbl) (Q_of_lbl lbl)) (P_sub p A idx)) ≤
          sq (classMult lbl) * ((p.v : Int) * (p.v : Int))) ∨
      (∃ lbl : Fin t → Nat, (∀ i, lbl i < (p.L ^ 2206) ^ s) ∧
        (s : Int) * sq (classMult lbl) * ((p.v : Int) ^ 6) ≤
          (p.L : Int) ^ 464 * rowEnergy (rows (Q_of_lbl lbl) K_int)) := by
    intro s
    induction s with
    | zero =>
      refine Or.inr ⟨fun _ => 0, fun _ => by simp, ?_⟩
      simp only [Int.ofNat_zero, Int.zero_mul]
      exact Int.mul_nonneg (int_pow_nonneg (by have := p.L_pos; omega) 464)
        (sumInt_nonneg (fun _ => norm_pos _))
    | succ s ih =>
      rcases ih with ⟨lbl, hbd, hgood⟩ | ⟨lbl, hbd, hpot⟩
      · refine Or.inl ⟨lbl, fun i => ?_, hgood⟩
        rw [Nat.pow_succ]
        have h1 : 1 ≤ p.L ^ 2206 := p.L_pow_ge_one 2206
        exact Nat.lt_of_lt_of_le (hbd i) (Nat.le_mul_of_pos_right _ h1)
      · by_cases hgood :
            (p.L : Int) ^ 136 * rowEnergy (rows (complement (classMult lbl) (Q_of_lbl lbl)) (P_sub p A idx)) ≤
              sq (classMult lbl) * ((p.v : Int) * (p.v : Int))
        · refine Or.inl ⟨lbl, fun i => ?_, hgood⟩
          rw [Nat.pow_succ]
          exact Nat.lt_of_lt_of_le (hbd i) (Nat.le_mul_of_pos_right _ (p.L_pow_ge_one 2206))
        · have hfail : sq (classMult lbl) * ((p.v : Int) * (p.v : Int)) <
              (p.L : Int) ^ 136 * rowEnergy (rows (complement (classMult lbl) (Q_of_lbl lbl)) (P_sub p A idx)) := by omega
          rcases refinement_step p A hcov ht_ub idx hinj hT ((p.L ^ 2206) ^ s) lbl hbd hfail with
            ⟨lbl', hbd', hstep⟩
          refine Or.inr ⟨lbl', fun i => by rw [Nat.pow_succ]; exact hbd' i, ?_⟩
          let n1 := classMult lbl
          let n2 := classMult lbl'
          have hn1_sq : 0 < sq n1 := Int.mul_pos (classMult_pos lbl) (classMult_pos lbl)
          change (s : Int) * sq n1 * ((p.v : Int) ^ 6) ≤ (p.L : Int) ^ 464 * rowEnergy (rows (Q_of_lbl lbl) K_int) at hpot
          have hpot_s := Int.mul_le_mul_of_nonneg_left hpot (sq_pos n2)
          have hcomb : sq n1 * (((s + 1 : Nat) : Int) * sq n2 * ((p.v : Int) ^ 6)) ≤
              sq n1 * ((p.L : Int) ^ 464 * rowEnergy (rows (Q_of_lbl lbl') K_int)) := by
            have hs1 : ((s + 1 : Nat) : Int) = (s : Int) + 1 := by omega
            rw [hs1]
            generalize (p.L : Int) ^ 464 = L464 at hpot_s hstep ⊢
            have eL : sq n1 * (((s : Int) + 1) * sq n2 * (p.v : Int) ^ 6) =
                sq n2 * ((s : Int) * sq n1 * (p.v : Int) ^ 6) + sq n1 * sq n2 * (p.v : Int) ^ 6 := by
              rw [Int.add_mul, Int.one_mul, Int.add_mul, Int.mul_add]; ac_rfl
            have eM : sq n2 * (L464 * rowEnergy (rows (Q_of_lbl lbl) K_int)) =
                L464 * (sq n2 * rowEnergy (rows (Q_of_lbl lbl) K_int)) := by ac_rfl
            have eR : sq n1 * (L464 * rowEnergy (rows (Q_of_lbl lbl') K_int)) =
                L464 * (sq n1 * rowEnergy (rows (Q_of_lbl lbl') K_int)) := by ac_rfl
            change sq n1 * sq n2 * (p.v : Int) ^ 6 +
                L464 * (sq n2 * rowEnergy (rows (Q_of_lbl lbl) K_int)) ≤
                L464 * (sq n1 * rowEnergy (rows (Q_of_lbl lbl') K_int)) at hstep
            omega
          exact Int.le_of_mul_le_mul_left hcomb hn1_sq
  -- Evaluate at s = L^481: the second branch contradicts K_int_energy_lt.
  rcases hind (p.L ^ 481) with ⟨lbl, hbd, hgood⟩ | ⟨lbl, _, hpot⟩
  · refine ⟨lbl, fun i => Nat.lt_of_lt_of_le (hbd i) p.class_budget_le_r, hgood⟩
  · exfalso
    let n := classMult lbl
    have hn_sq : 0 < sq n := Int.mul_pos (classMult_pos lbl) (classMult_pos lbl)
    -- Contraction: rowEnergy (rows Q K_int) ≤ sq n * rowEnergy K_int
    have hcontr : rowEnergy (rows (Q_of_lbl lbl) K_int) ≤ sq n * rowEnergy K_int := by
      have hsp := rows_split (split_of_classes n (Q_of_lbl lbl) (Q_of_lbl_classes lbl).sym
        (Q_of_lbl_classes lbl).same (Q_of_lbl_classes lbl).sums) K_int
      have hnn : 0 ≤ rowEnergy (rows (complement n (Q_of_lbl lbl)) K_int) :=
        sumInt_nonneg (fun _ => norm_pos _)
      omega
    have hK_lt : rowEnergy K_int < (p.L : Int) ^ 17 * ((p.v : Int) ^ 6) := K_int_energy_lt p A hcov ht_ub idx hinj hT
    have hL464_pos : 0 < (p.L : Int) ^ 464 := int_pow_pos (by have := p.L_pos; omega) 464
    have h1 := Int.mul_le_mul_of_nonneg_left hcontr (Int.le_of_lt hL464_pos)
    have h2 := Int.mul_lt_mul_of_pos_left hK_lt (Int.mul_pos hL464_pos hn_sq)
    have hp481 : (p.L : Int) ^ 464 * (p.L : Int) ^ 17 = (p.L : Int) ^ 481 := (int_pow_add (p.L : Int) 464 17).symm
    have hcast : ((p.L ^ 481 : Nat) : Int) = (p.L : Int) ^ 481 := cast_nat_pow p.L 481
    change ((p.L ^ 481 : Nat) : Int) * sq n * ((p.v : Int) ^ 6) ≤ _ at hpot
    rw [hcast] at hpot
    generalize _h464 : (p.L : Int) ^ 464 = L464 at hpot h1 h2 hp481
    generalize h481 : (p.L : Int) ^ 481 = L481 at hpot hp481
    have e1 : L464 * (sq n * rowEnergy K_int) = L464 * sq n * rowEnergy K_int := by ac_rfl
    have e2 : L464 * sq n * ((p.L : Int) ^ 17 * (p.v : Int) ^ 6) =
        (L464 * (p.L : Int) ^ 17) * sq n * (p.v : Int) ^ 6 := by ac_rfl
    rw [e2, hp481] at h2
    omega

end SubsetT

end DivLean
