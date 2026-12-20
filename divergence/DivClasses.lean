import DivGain

/-!
Partitions and finite matrix estimates for Proof.md.

  1. Constructing scaled averaging matrices `Classes n Q` from arbitrary finite
     partitions (`Fin t → Nat`) and proving refinement compatibility.
  2. Exact upper-clipping + least-squares projection error bound (Section 2).
  3. 2-Lipschitz within-class variance theorem for `f(x) = if 0 < x then 1 + x else 0` (Eq. 9).
  4. Total mass preservation `total (rows Q B) = n * total B` and Cauchy bound
     `n^2 * (total B)^2 ≤ t^2 * rowEnergy (rows Q B)` (deduction of Eq. 7 from Eq. 11).
  5. Positive-position counting bound `#{P > 0} ≤ total C + ||C - f(P)||_F^2` (Eq. 7).
  6. Raw covering-array removed-block off-diagonal identity & bound (Eq. 8).
  7. Raw covering-array Section 4 triangle re-indexing and exact integer Cauchy closure.
  8. Exact radical-free `v`-copy matrix/vector equivalence (appendix of Proof.md).
-/
namespace DivClasses
open DivCounting DivAveraging
set_option maxHeartbeats 2000000

/-! ## Helper: Finite Products and Divisibility -/

def prodInt : (m : Nat) → (Fin m → Int) → Int
  | 0, _ => 1
  | m + 1, f => prodInt m (fun i => f i.castSucc) * f (Fin.last m)

theorem prodInt_pos {m : Nat} {f : Fin m → Int} (hf : ∀ i, 0 < f i) :
    0 < prodInt m f := by
  induction m with
  | zero => simp [prodInt]
  | succ m ih =>
    simp only [prodInt]
    exact Int.mul_pos (ih (fun i => hf i.castSucc)) (hf (Fin.last m))

theorem dvd_prodInt {m : Nat} (f : Fin m → Int) (i : Fin m) :
    f i ∣ prodInt m f := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [prodInt]
    cases i using Fin.lastCases with
    | last => exact ⟨prodInt m (fun j => f j.castSucc), Int.mul_comm _ _⟩
    | cast j =>
      rcases ih (fun k => f k.castSucc) j with ⟨q, hq⟩
      refine ⟨q * f (Fin.last m), ?_⟩
      rw [hq]; ac_rfl

theorem sumInt_indicator_mul {m : Nat} (p : Fin m → Prop) [DecidablePred p] (c : Int) :
    sumInt m (fun j => if p j then c else 0) =
      c * sumInt m (fun j => if p j then 1 else 0) := by
  rw [← sumInt_mul_left]
  apply sumInt_congr; intro j
  by_cases h : p j <;> simp [h]

/-! ## Part 1: Partition-to-Matrix Construction & Refinement -/

section PartitionBuild
variable {t : Nat}

def classSize (lbl : Fin t → Nat) (i : Fin t) : Int :=
  sumInt t (fun j => if lbl i = lbl j then 1 else 0)

theorem classSize_pos (lbl : Fin t → Nat) (i : Fin t) : 0 < classSize lbl i := by
  unfold classSize
  have hle : sumInt t (fun j => if i = j then (1 : Int) else 0) ≤
      sumInt t (fun j => if lbl i = lbl j then 1 else 0) := by
    apply sumInt_mono; intro j
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hl : lbl i = lbl j <;> simp [hij, hl]
  rw [sumInt_delta_sym i (fun _ => 1)] at hle
  omega

theorem classSize_eq_of_lbl (lbl : Fin t → Nat) {i j : Fin t} (h : lbl i = lbl j) :
    classSize lbl i = classSize lbl j := by
  unfold classSize
  apply sumInt_congr; intro k
  rw [h]

def classMult (lbl : Fin t → Nat) : Int := prodInt t (classSize lbl)

theorem classMult_pos (lbl : Fin t → Nat) : 0 < classMult lbl :=
  prodInt_pos (classSize_pos lbl)

def Q_of_lbl (lbl : Fin t → Nat) : Mat t :=
  fun i j => if lbl i = lbl j then classMult lbl / classSize lbl i else 0

theorem Q_of_lbl_nonneg (lbl : Fin t → Nat) (i j : Fin t) :
    0 ≤ Q_of_lbl lbl i j := by
  unfold Q_of_lbl
  split
  · exact Int.ediv_nonneg (Int.le_of_lt (classMult_pos lbl))
      (Int.le_of_lt (classSize_pos lbl i))
  · exact Int.le_refl 0

theorem Q_of_lbl_pos_of_eq (lbl : Fin t → Nat) {i j : Fin t} (h : lbl i = lbl j) :
    0 < Q_of_lbl lbl i j := by
  unfold Q_of_lbl
  simp only [h, ↓reduceIte]
  have hdvd := dvd_prodInt (classSize lbl) i
  have hmul : classSize lbl i * (classMult lbl / classSize lbl i) = classMult lbl :=
    Int.mul_ediv_cancel' hdvd
  have hp := classMult_pos lbl
  have hs := classSize_pos lbl i
  by_cases hle : classMult lbl / classSize lbl i ≤ 0
  · have hnp : classSize lbl i * (classMult lbl / classSize lbl i) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hs) hle
    omega
  · omega

theorem Q_of_lbl_classes (lbl : Fin t → Nat) :
    Classes (classMult lbl) (Q_of_lbl lbl) where
  sym := by
    intro i j
    unfold Q_of_lbl
    by_cases h : lbl i = lbl j
    · have h' : lbl j = lbl i := h.symm
      rw [if_pos h, if_pos h', classSize_eq_of_lbl lbl h]
    · have h' : lbl j ≠ lbl i := fun heq => h heq.symm
      rw [if_neg h, if_neg h']
  same := by
    intro i j hne
    have hlbl : lbl i = lbl j := by
      unfold Q_of_lbl at hne
      by_cases h : lbl i = lbl j
      · exact h
      · simp [h] at hne
    funext k
    unfold Q_of_lbl
    rw [hlbl, classSize_eq_of_lbl lbl hlbl]
  sums := by
    intro i
    unfold Q_of_lbl
    rw [sumInt_indicator_mul (fun j => lbl i = lbl j) (classMult lbl / classSize lbl i)]
    change (classMult lbl / classSize lbl i) * classSize lbl i = classMult lbl
    rw [Int.mul_comm]
    exact Int.mul_ediv_cancel' (dvd_prodInt (classSize lbl) i)

def scaleMat (c : Int) (M : Mat t) : Mat t := fun i j => c * M i j

theorem classes_scale {n : Int} {P : Mat t} (p : Classes n P) (c : Int) :
    Classes (c * n) (scaleMat c P) where
  sym := fun i j => by unfold scaleMat; rw [p.sym i j]
  same := by
    intro i j hne
    unfold scaleMat at hne
    have hPne : P i j ≠ 0 := fun hz => hne (by rw [hz, Int.mul_zero])
    funext k
    unfold scaleMat
    rw [p.same i j hPne]
  sums := by
    intro i
    unfold scaleMat
    rw [sumInt_mul_left, p.sums i]

/-- Scaling two nested label partitions to their common multiplier `n1 * n2`
    gives `Classes` structures satisfying the exact `refines` hypothesis of `DivAveraging.nested_gain`. -/
theorem refine_classes (lbl1 lbl2 : Fin t → Nat)
    (href : ∀ i j, lbl2 i = lbl2 j → lbl1 i = lbl1 j) :
    let n1 := classMult lbl1
    let n2 := classMult lbl2
    let P := scaleMat n2 (Q_of_lbl lbl1)
    let Q := scaleMat n1 (Q_of_lbl lbl2)
    0 < n1 * n2 ∧
    Classes (n1 * n2) P ∧
    Classes (n1 * n2) Q ∧
    (∀ i j, Q i j ≠ 0 → P i = P j) := by
  intro n1 n2 P Q
  have hn1 : 0 < n1 := classMult_pos lbl1
  have hn2 : 0 < n2 := classMult_pos lbl2
  refine ⟨Int.mul_pos hn1 hn2, ?_, ?_, ?_⟩
  · have h := classes_scale (Q_of_lbl_classes lbl1) n2
    rw [Int.mul_comm n2 n1] at h
    exact h
  · exact classes_scale (Q_of_lbl_classes lbl2) n1
  · intro i j hne
    have h2 : lbl2 i = lbl2 j := by
      change n1 * Q_of_lbl lbl2 i j ≠ 0 at hne
      unfold Q_of_lbl at hne
      by_cases h : lbl2 i = lbl2 j
      · exact h
      · simp [h] at hne
    have h1 : lbl1 i = lbl1 j := href i j h2
    have hpos : 0 < Q_of_lbl lbl1 i j := Q_of_lbl_pos_of_eq lbl1 h1
    funext k
    change n2 * Q_of_lbl lbl1 i k = n2 * Q_of_lbl lbl1 j k
    rw [(Q_of_lbl_classes lbl1).same i j (by omega)]

end PartitionBuild

/-! ## Part 2: Upper-Clipping & Least-Squares Projection Bound (Section 2) -/

section Clipping
variable {t : Nat}

def clipUpper (C x : Int) : Int := if x ≤ C then x else C

theorem clip_entry_le (u e C : Int) (hu : u ≤ C) :
    sq ((u + e) - clipUpper C (u + e)) ≤ sq e := by
  unfold clipUpper sq
  split
  · have h0 : (u + e) - (u + e) = 0 := by omega
    rw [h0, Int.mul_zero]
    exact int_sq_nonneg e
  · have hpos : 0 ≤ (u + e) - C := by omega
    have hle : (u + e) - C ≤ e := by omega
    exact Int.mul_le_mul hle hle hpos (Int.le_trans hpos hle)

theorem act_complement_const_zero {n : Int} {Q : Mat t} (q : Classes n Q)
    (w : Fin t → Int) (hconst : ∀ i j, Q i j ≠ 0 → w i = w j) (i : Fin t) :
    act (complement n Q) w i = 0 := by
  rw [residual]
  have hQ : act Q w i = n * w i := by
    unfold act
    have h1 : ∀ j, Q i j * w j = Q i j * w i := by
      intro j
      by_cases hz : Q i j = 0
      · simp [hz]
      · rw [hconst i j hz]
    rw [sumInt_congr h1, sumInt_mul_right, q.sums i]
  omega

theorem act_sub (M : Mat t) (a b : Fin t → Int) (i : Fin t) :
    act M (fun j => a j - b j) i = act M a i - act M b i := by
  unfold act
  simp only [Int.mul_sub, sumInt_sub]

/-- Section 2 clipped least-squares bound: if `z = uvec + e`, `uvec ≤ C`, and `Q'`
    is constant on `clipUpper C ∘ z`, then `||(nI - Q') z||^2 ≤ n^2 ||e||^2`. -/
theorem clip_residual_le {n : Int} {Q' : Mat t} (q' : Classes n Q')
    (z uvec e : Fin t → Int) (C : Int)
    (hdec : ∀ i, z i = uvec i + e i)
    (hu : ∀ i, uvec i ≤ C)
    (hconst : ∀ i j, Q' i j ≠ 0 → clipUpper C (z i) = clipUpper C (z j)) :
    norm2 (act (complement n Q') z) ≤ sq n * norm2 e := by
  let zc : Fin t → Int := fun i => clipUpper C (z i)
  have hzero : ∀ i, act (complement n Q') zc i = 0 :=
    act_complement_const_zero q' zc hconst
  have hshift : act (complement n Q') z = act (complement n Q') (fun i => z i - zc i) := by
    funext i
    rw [act_sub, hzero i, Int.sub_zero]
  rw [hshift]
  have hsplit := split_of_classes n Q' q'.sym q'.same q'.sums (fun i => z i - zc i)
  have hQnn := norm_pos (act Q' (fun i => z i - zc i))
  have hdiff : norm2 (fun i => z i - zc i) ≤ norm2 e := by
    unfold norm2
    apply sumInt_mono; intro i
    show sq (z i - clipUpper C (z i)) ≤ sq (e i)
    rw [hdec i]
    exact clip_entry_le (uvec i) (e i) C (hu i)
  have hmul := Int.mul_le_mul_of_nonneg_left hdiff (sq_pos n)
  omega

/-- Exact vector decomposition `(nI - P) z = (Q' - P) uvec + (nI - Q') z + (Q' - P) e`. -/
theorem diff_decomp_identity (n : Int) (P Q' : Mat t) (z uvec e : Fin t → Int)
    (hdec : ∀ i, z i = uvec i + e i) (i : Fin t) :
    act (complement n P) z i =
      act (diff Q' P) uvec i + act (complement n Q') z i + act (diff Q' P) e i := by
  rw [residual, residual]
  have hD : ∀ v : Fin t → Int, act (diff Q' P) v i = act Q' v i - act P v i := by
    intro v; unfold act diff; simp only [Int.sub_mul, sumInt_sub]
  have hadd : ∀ M : Mat t, act M z i = act M uvec i + act M e i := by
    intro M; unfold act
    have h1 : ∀ j, M i j * z j = M i j * uvec j + M i j * e j := by
      intro j; rw [hdec j, Int.mul_add]
    rw [sumInt_congr h1, sumInt_add]
  rw [hD uvec, hD e, hadd Q', hadd P]
  omega

end Clipping

/-! ## Part 3: 2-Lipschitz Within-Class Variance Theorem (Eq. 9) -/

section VarianceLipschitz
variable {t : Nat}

def fPos (x : Int) : Int := if 0 < x then 1 + x else 0

theorem fPos_lipschitz (a b : Int) : sq (fPos a - fPos b) ≤ 4 * sq (a - b) := by
  unfold fPos sq
  by_cases ha : 0 < a <;> by_cases hb : 0 < b
  · simp only [ha, hb, ↓reduceIte]
    have h : 1 + a - (1 + b) = a - b := by omega
    rw [h]
    have hnn := int_sq_nonneg (a - b)
    omega
  · simp only [ha, hb, ↓reduceIte, Int.sub_zero]
    have h1 : 0 ≤ 1 + a := by omega
    have h2 : 1 + a ≤ 2 * (a - b) := by omega
    have h3 := Int.mul_le_mul h2 h2 h1 (Int.le_trans h1 h2)
    have h4 : 2 * (a - b) * (2 * (a - b)) = 4 * ((a - b) * (a - b)) := by
      have : 2 * (a - b) * (2 * (a - b)) = (2 * 2) * ((a - b) * (a - b)) := by ac_rfl
      rw [this]; rfl
    omega
  · simp only [ha, hb, ↓reduceIte]
    have h1 : 0 ≤ 1 + b := by omega
    have h2 : 1 + b ≤ 2 * (b - a) := by omega
    have h3 := Int.mul_le_mul h2 h2 h1 (Int.le_trans h1 h2)
    have h4 : (0 - (1 + b)) * (0 - (1 + b)) = (1 + b) * (1 + b) := by
      rw [Int.zero_sub, Int.neg_mul_neg]
    have h5 : 2 * (b - a) * (2 * (b - a)) = 4 * ((a - b) * (a - b)) := by
      have hba : (b - a) * (b - a) = (a - b) * (a - b) := by
        have : b - a = -(a - b) := by omega
        rw [this, Int.neg_mul_neg]
      have hm : 2 * (b - a) * (2 * (b - a)) = (2 * 2) * ((b - a) * (b - a)) := by ac_rfl
      rw [hm, hba]; rfl
    omega
  · simp only [ha, hb, ↓reduceIte, Int.sub_self, Int.mul_zero]
    have hnn := int_sq_nonneg (a - b)
    omega

/-- Exact scaled within-class variance identity:
    `2 * ||(nI - Q) z||^2 = n * ∑_{i,j} Q_{ij} (z_i - z_j)^2`. -/
theorem variance_identity {n : Int} {Q : Mat t} (q : Classes n Q) (z : Fin t → Int) :
    2 * norm2 (act (complement n Q) z) =
      n * sumInt t (fun i => sumInt t (fun j => Q i j * sq (z i - z j))) := by
  have hexp : ∀ i j, Q i j * sq (z i - z j) =
      Q i j * sq (z i) + Q i j * sq (z j) - 2 * (z i * (Q i j * z j)) := by
    intro i j
    unfold sq
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have c1 : Q i j * (z i * z j) = z i * (Q i j * z j) := by ac_rfl
    have c2 : Q i j * (z j * z i) = z i * (Q i j * z j) := by ac_rfl
    rw [c1, c2]
    omega
  rw [sumInt_congr (fun i => sumInt_congr (fun j => hexp i j))]
  simp only [sumInt_sub, sumInt_add]
  have h1 : sumInt t (fun i => sumInt t (fun j => Q i j * sq (z i))) = n * norm2 z := by
    have hr : ∀ i, sumInt t (fun j => Q i j * sq (z i)) = n * sq (z i) := by
      intro i; rw [sumInt_mul_right, q.sums i]
    rw [sumInt_congr hr, sumInt_mul_left]; rfl
  have h2 : sumInt t (fun i => sumInt t (fun j => Q i j * sq (z j))) = n * norm2 z := by
    rw [sumInt_swap]
    have hc : ∀ j, sumInt t (fun i => Q i j * sq (z j)) = n * sq (z j) := by
      intro j
      rw [sumInt_mul_right, sumInt_congr (fun i => q.sym i j), q.sums j]
    rw [sumInt_congr hc, sumInt_mul_left]; rfl
  have h3 : n * sumInt t (fun i => sumInt t (fun j => 2 * (z i * (Q i j * z j)))) =
      2 * norm2 (act Q z) := by
    have hinner : ∀ i, sumInt t (fun j => 2 * (z i * (Q i j * z j))) =
        2 * (z i * act Q z i) := by
      intro i
      rw [sumInt_mul_left, sumInt_mul_left]; rfl
    rw [sumInt_congr hinner, sumInt_mul_left]
    have hcompat := compatible n Q Q q.same q.sym q.sums z
    -- compatible gives: ∑_i (act Q z i * act Q z i) = ∑_i n * (act Q z i * z i)
    have heq : n * sumInt t (fun i => z i * act Q z i) = norm2 (act Q z) := by
      unfold norm2 sq
      rw [hcompat, ← sumInt_mul_left]
      apply sumInt_congr; intro i; ac_rfl
    have hmul : n * (2 * sumInt t (fun i => z i * act Q z i)) =
        2 * (n * sumInt t (fun i => z i * act Q z i)) := by ac_rfl
    rw [hmul, heq]
  have hsplit := split_of_classes n Q q.sym q.same q.sums z
  rw [h1, h2, Int.mul_sub, Int.mul_add, h3]
  unfold sq at hsplit
  have hn2 : n * (n * norm2 z) = n * n * norm2 z := by ac_rfl
  omega

/-- Vector 2-Lipschitz contraction under within-class deviation (Section 3, Eq. 9). -/
theorem variance_fPos_le {n : Int} {Q : Mat t} (q : Classes n Q)
    (hn : 0 ≤ n) (hp : ∀ i j, 0 ≤ Q i j) (z : Fin t → Int) :
    norm2 (act (complement n Q) (fun i => fPos (z i))) ≤
      4 * norm2 (act (complement n Q) z) := by
  have h1 := variance_identity q (fun i => fPos (z i))
  have h2 := variance_identity q z
  have hmono : sumInt t (fun i => sumInt t (fun j => Q i j * sq (fPos (z i) - fPos (z j)))) ≤
      4 * sumInt t (fun i => sumInt t (fun j => Q i j * sq (z i - z j))) := by
    rw [← sumInt_mul_left]
    apply sumInt_mono; intro i
    rw [← sumInt_mul_left]
    apply sumInt_mono; intro j
    have hlip := fPos_lipschitz (z i) (z j)
    have hm := Int.mul_le_mul_of_nonneg_left hlip (hp i j)
    have hassoc : Q i j * (4 * sq (z i - z j)) = 4 * (Q i j * sq (z i - z j)) := by ac_rfl
    omega
  have hmn := Int.mul_le_mul_of_nonneg_left hmono hn
  have h4 : n * (4 * sumInt t (fun i => sumInt t (fun j => Q i j * sq (z i - z j)))) =
      4 * (n * sumInt t (fun i => sumInt t (fun j => Q i j * sq (z i - z j)))) := by ac_rfl
  omega

/-- Matrix Frobenius lift of the 2-Lipschitz bound (Eq. 9). -/
theorem matrix_variance_fPos_le {n : Int} {Q : Mat t} (q : Classes n Q)
    (hn : 0 ≤ n) (hp : ∀ i j, 0 ≤ Q i j) (A : Mat t) :
    rowEnergy (rows (complement n Q) (fun i j => fPos (A i j))) ≤
      4 * rowEnergy (rows (complement n Q) A) := by
  unfold rowEnergy rows
  rw [← sumInt_mul_left]
  exact sumInt_mono (fun i => variance_fPos_le q hn hp (A i))

end VarianceLipschitz

/-! ## Part 4 & 5: Mass Preservation, Cauchy on `Q B'`, and Positive Count (Eq. 7) -/

section Eq7Bridges
variable {t : Nat}

theorem total_rows_Q {n : Int} {Q : Mat t} (q : Classes n Q) (B : Mat t) :
    total (rows Q B) = n * total B := by
  unfold total rows act
  rw [← sumInt_mul_left]
  apply sumInt_congr; intro i
  rw [sumInt_swap]
  have hc : ∀ s, sumInt t (fun j => Q j s * B i s) = n * B i s := by
    intro s
    rw [sumInt_mul_right, sumInt_congr (fun j => q.sym j s), q.sums s]
  rw [sumInt_congr hc, sumInt_mul_left]

/-- Exact integer Cauchy bound for `∑ B' = ∑ Q B' ≤ t ||Q B'||_F`. -/
theorem total_sq_le_rowEnergy {n : Int} {Q : Mat t} (q : Classes n Q) (B : Mat t) :
    sq n * sq (total B) ≤ ((t : Int) * (t : Int)) * rowEnergy (rows Q B) := by
  let M := rows Q B
  have htot : total M = n * total B := total_rows_Q q B
  have hc1 := cauchy_int t (fun i => sumInt t (M i))
  have hc2 : sumInt t (fun i => sumInt t (M i) * sumInt t (M i)) ≤
      (t : Int) * rowEnergy M := by
    unfold rowEnergy norm2 sq
    rw [← sumInt_mul_left]
    exact sumInt_mono (fun i => cauchy_int t (M i))
  have ht0 : 0 ≤ (t : Int) := by omega
  have hmul := Int.mul_le_mul_of_nonneg_left hc2 ht0
  have hsq : total M * total M = sq n * sq (total B) := by
    rw [htot]; unfold sq; ac_rfl
  change total M * total M ≤ (t : Int) * sumInt t (fun i => sumInt t (M i) * sumInt t (M i)) at hc1
  have hassoc : (t : Int) * ((t : Int) * rowEnergy M) = ((t : Int) * (t : Int)) * rowEnergy M := by ac_rfl
  change sq n * sq (total B) ≤ ((t : Int) * (t : Int)) * rowEnergy M
  omega

/-- Positive-position counting bound: every entry with `P_T r s > 0` either has
    `C r s ≥ 1` or contributes at least `4 ≥ 1` to `||C - fPos(P_T)||_F^2`. -/
theorem pos_count_le (P_T C : Mat t) (hc : ∀ r s, 0 ≤ C r s) :
    sumInt t (fun r => sumInt t (fun s => if 0 < P_T r s then 1 else 0)) ≤
      total C + rowEnergy (fun r s => C r s - fPos (P_T r s)) := by
  unfold total rowEnergy norm2
  rw [← sumInt_add]
  apply sumInt_mono; intro r
  rw [← sumInt_add]
  apply sumInt_mono; intro s
  have hcs := hc r s
  have hsqnn := sq_pos (C r s - fPos (P_T r s))
  by_cases hp : 0 < P_T r s
  · simp only [hp, ↓reduceIte]
    by_cases hcz : C r s = 0
    · unfold fPos sq
      simp only [hp, ↓reduceIte, hcz]
      have hge : 2 ≤ 1 + P_T r s := by omega
      have hsq : 4 ≤ (0 - (1 + P_T r s)) * (0 - (1 + P_T r s)) := by
        rw [Int.zero_sub, Int.neg_mul_neg]
        exact Int.mul_le_mul hge hge (by omega) (by omega)
      omega
    · omega
  · simp only [hp, ↓reduceIte]; omega

end Eq7Bridges

/-! ## Part 6 & 7: Raw Covering-Array Removed-Block & Section 4 Bridges -/

section RawCoveringArray
variable {N v : Nat} (A : Fin N → Fin (v + 2) → Fin v)

/-- Exact removed-block off-diagonal identity (Section 3, Eq. 8) directly on raw array A. -/
theorem removed_block_identity (T : Fin N → Int) (hT : ∀ r, T r = 0 ∨ T r = 1)
    (c0 : Fin (v + 2)) (a0 : Fin v) :
    let inTx : Fin N → Int := fun r => T r * B_arr A r c0 a0
    sumInt N (fun r => sumInt N (fun s =>
      if r = s then 0 else inTx r * inTx s * (m_arr A r s - 1))) =
    sumInt N (fun r => inTx r * sumInt (v + 2) (fun c =>
      if c = c0 then 0 else sumInt N (fun s => inTx s * B_arr A s c (A r c)) - 1)) := by
  intro inTx
  have hin01 : ∀ r, inTx r = 0 ∨ inTx r = 1 := by
    intro r
    change T r * B_arr A r c0 a0 = 0 ∨ T r * B_arr A r c0 a0 = 1
    unfold B_arr ind
    rcases hT r with ht | ht <;> by_cases hb : A r c0 = a0 <;> simp [ht, hb]
  -- Rewrite (m_arr A r s - 1) on inTx r * inTx s = 1 as sum over c ≠ c0 of ind(A r c = A s c)
  have hm_other : ∀ r s, inTx r * inTx s * (m_arr A r s - 1) =
      inTx r * inTx s * sumInt (v + 2) (fun c => if c = c0 then 0 else B_arr A s c (A r c)) := by
    intro r s
    rcases hin01 r with hr0 | hr1
    · simp [hr0]
    · rcases hin01 s with hs0 | hs1
      · simp [hs0]
      · rw [hr1, hs1, Int.one_mul, Int.one_mul]
        have hr_a0 : A r c0 = a0 := by
          change T r * B_arr A r c0 a0 = 1 at hr1
          unfold B_arr ind at hr1
          by_cases h : A r c0 = a0
          · exact h
          · simp [h] at hr1
        have hs_a0 : A s c0 = a0 := by
          change T s * B_arr A s c0 a0 = 1 at hs1
          unfold B_arr ind at hs1
          by_cases h : A s c0 = a0
          · exact h
          · simp [h] at hs1
        unfold m_arr
        have hsplit : ∀ c : Fin (v + 2), ind (A r c = A s c) =
            (if c = c0 then 1 else 0) + (if c = c0 then 0 else B_arr A s c (A r c)) := by
          intro c
          by_cases hc : c = c0
          · subst hc; unfold ind; simp [hr_a0, hs_a0]
          · simp only [hc, ↓reduceIte, Int.zero_add]
            unfold B_arr ind
            by_cases h : A r c = A s c
            · simp [h]
            · have h' : A s c ≠ A r c := fun heq => h heq.symm
              simp [h, h']
        rw [sumInt_congr hsplit, sumInt_add, sumInt_delta c0 (fun _ => 1)]
        omega
  apply sumInt_congr; intro r
  -- For fixed r, swap s and c on LHS
  have h1 : ∀ s, (if r = s then (0 : Int) else inTx r * inTx s * (m_arr A r s - 1)) =
      sumInt (v + 2) (fun c => if c = c0 then 0 else
        (if r = s then 0 else inTx r * inTx s * B_arr A s c (A r c))) := by
    intro s
    by_cases hrs : r = s
    · simp [hrs, sumInt_zero]
    · simp only [hrs, ↓reduceIte, hm_other r s, ← sumInt_mul_left]
      apply sumInt_congr; intro c
      by_cases hc : c = c0 <;> simp [hc]
  rw [sumInt_congr h1, sumInt_swap, ← sumInt_mul_left]
  apply sumInt_congr; intro c
  by_cases hc : c = c0
  · simp [hc, sumInt_zero]
  · simp only [hc, ↓reduceIte]
    have hsplit_s : ∀ s, (if r = s then (0 : Int) else inTx r * inTx s * B_arr A s c (A r c)) =
        inTx r * (inTx s * B_arr A s c (A r c)) - (if r = s then inTx r * inTx s * B_arr A s c (A r c) else 0) := by
      intro s; by_cases hrs : r = s
      · simp only [hrs, ↓reduceIte]
        have hEq : inTx s * (inTx s * B_arr A s c (A s c)) = inTx s * inTx s * B_arr A s c (A s c) := by ac_rfl
        omega
      · simp only [hrs, ↓reduceIte, Int.sub_zero]; ac_rfl
    rw [sumInt_congr hsplit_s, sumInt_sub, sumInt_mul_left, sumInt_delta_sym]
    -- At s = r, B_arr A r c (A r c) = 1 and inTx r * inTx r = inTx r
    have hBrr : B_arr A r c (A r c) = 1 := by unfold B_arr ind; simp
    have hrr : inTx r * inTx r = inTx r := by
      rcases hin01 r with h | h <;> simp [h]
    rw [hBrr, Int.mul_one, hrr, Int.mul_sub, Int.mul_one]

/-- Removed-block off-diagonal bound (Eq. 8): `≤ hMax * d_x` whenever every `r ∈ T`
    has `h_arr A r ≤ hMax` and every cell excess satisfies `cell - 1 ≤ exc` and `0 ≤ exc`. -/
theorem removed_block_bound (T : Fin N → Int) (hT : ∀ r, T r = 0 ∨ T r = 1)
    (c0 : Fin (v + 2)) (a0 : Fin v) (hMax : Int)
    (h_le : ∀ r, T r = 1 → h_arr A r ≤ hMax)
    (h_exc_nn : ∀ c a, 0 ≤ exc A c a)
    (h_cell : ∀ c1 a1 c2 a2, c1 ≠ c2 → cell A c1 a1 c2 a2 - 1 ≤ exc A c2 a2) :
    let inTx : Fin N → Int := fun r => T r * B_arr A r c0 a0
    sumInt N (fun r => sumInt N (fun s =>
      if r = s then 0 else inTx r * inTx s * (m_arr A r s - 1))) ≤
    hMax * sumInt N inTx := by
  intro inTx
  rw [removed_block_identity A T hT c0 a0]
  rw [← sumInt_mul_left]
  apply sumInt_mono; intro r
  have hin01 : inTx r = 0 ∨ inTx r = 1 := by
    change T r * B_arr A r c0 a0 = 0 ∨ T r * B_arr A r c0 a0 = 1
    unfold B_arr ind
    rcases hT r with ht | ht <;> by_cases hb : A r c0 = a0 <;> simp [ht, hb]
  rcases hin01 with hr0 | hr1
  · change inTx r * _ ≤ hMax * inTx r
    rw [hr0, Int.zero_mul, Int.mul_zero]; exact Int.le_refl 0
  · change inTx r * _ ≤ hMax * inTx r
    rw [hr1, Int.one_mul, Int.mul_one]
    have hTr1 : T r = 1 := by
      change T r * B_arr A r c0 a0 = 1 at hr1
      rcases hT r with ht | ht
      · simp [ht] at hr1
      · exact ht
    have hsum_le : sumInt (v + 2) (fun c =>
        if c = c0 then 0 else sumInt N (fun s => inTx s * B_arr A s c (A r c)) - 1) ≤
        h_arr A r := by
      unfold h_arr
      apply sumInt_mono; intro c
      by_cases hc : c = c0
      · simp only [hc, ↓reduceIte]; exact h_exc_nn c0 (A r c0)
      · simp only [hc, ↓reduceIte]
        have hle_cell : sumInt N (fun s => inTx s * B_arr A s c (A r c)) ≤
            cell A c0 a0 c (A r c) := by
          unfold cell
          apply sumInt_mono; intro s
          change T s * B_arr A s c0 a0 * B_arr A s c (A r c) ≤ B_arr A s c0 a0 * B_arr A s c (A r c)
          have hBnn : 0 ≤ B_arr A s c0 a0 * B_arr A s c (A r c) := by
            unfold B_arr ind
            by_cases h1 : A s c0 = a0 <;> by_cases h2 : A s c = A r c <;> simp [h1, h2]
          rcases hT s with ht | ht
          · rw [ht, Int.zero_mul, Int.zero_mul]; exact hBnn
          · rw [ht, Int.one_mul]; exact Int.le_refl _
        have hc0ne : c0 ≠ c := fun h => hc h.symm
        have hcell_exc := h_cell c0 a0 c (A r c) hc0ne
        omega
    exact Int.le_trans hsum_le (h_le r hTr1)

/-- Section 4 triangle re-indexing identity and upper bound directly on raw covering array A. -/
theorem triangle_reindex_le (G : Fin N → Int) :
    let W : Mat N := fun r s => if G r = 1 ∧ G s = 1 ∧ 0 < P_arr A r s then 1 else 0
    let Z : Mat N := fun r s => if G r = 1 ∧ G s = 1 ∧ P_arr A r s < 0 then 1 else 0
    let U : Mat N := fun r s => if G r = 1 ∧ G s = 1 ∧ P_arr A r s ≠ 0 then 1 else 0
    sumInt N (fun r => sumInt N (fun s => sumInt N (fun u => W r s * W r u * Z s u))) ≤
    sumInt N (fun s => sumInt N (fun r => sumInt N (fun u => U s r * U s u * W r u))) := by
  intro W Z U
  have hPsym : ∀ r s, P_arr A r s = P_arr A s r := by
    intro r s
    unfold P_arr m_arr
    have hm : sumInt (v + 2) (fun c => ind (A r c = A s c)) =
        sumInt (v + 2) (fun c => ind (A s c = A r c)) := by
      apply sumInt_congr; intro c; unfold ind
      by_cases h : A r c = A s c
      · simp [h]
      · have h' : A s c ≠ A r c := fun heq => h heq.symm
        simp [h, h']
    have heq : (if r = s then (v : Int) else 0) = (if s = r then (v : Int) else 0) := by
      by_cases h : r = s
      · subst h; simp
      · have h' : s ≠ r := fun heq => h heq.symm
        simp [h, h']
    rw [hm, heq]
  have hWsym : ∀ r s, W r s = W s r := by
    intro r s
    change (if G r = 1 ∧ G s = 1 ∧ 0 < P_arr A r s then (1 : Int) else 0) =
      (if G s = 1 ∧ G r = 1 ∧ 0 < P_arr A s r then 1 else 0)
    rw [hPsym r s]
    by_cases h1 : G r = 1 <;> by_cases h2 : G s = 1 <;> by_cases h3 : 0 < P_arr A s r <;>
      simp [h1, h2, h3]
  rw [sumInt_swap]
  apply sumInt_mono; intro s
  apply sumInt_mono; intro r
  apply sumInt_mono; intro u
  rw [hWsym r s]
  -- Pointwise: W s r * W r u * Z s u ≤ U s r * U s u * W r u
  have hWU : ∀ a b, W a b ≤ U a b := by
    intro a b
    change (if G a = 1 ∧ G b = 1 ∧ 0 < P_arr A a b then (1 : Int) else 0) ≤
      (if G a = 1 ∧ G b = 1 ∧ P_arr A a b ≠ 0 then 1 else 0)
    by_cases h : G a = 1 ∧ G b = 1 ∧ 0 < P_arr A a b
    · have h' : G a = 1 ∧ G b = 1 ∧ P_arr A a b ≠ 0 := ⟨h.1, h.2.1, by omega⟩
      rw [if_pos h, if_pos h']; exact Int.le_refl 1
    · rw [if_neg h]; split <;> omega
  have hZU : ∀ a b, Z a b ≤ U a b := by
    intro a b
    change (if G a = 1 ∧ G b = 1 ∧ P_arr A a b < 0 then (1 : Int) else 0) ≤
      (if G a = 1 ∧ G b = 1 ∧ P_arr A a b ≠ 0 then 1 else 0)
    by_cases h : G a = 1 ∧ G b = 1 ∧ P_arr A a b < 0
    · have h' : G a = 1 ∧ G b = 1 ∧ P_arr A a b ≠ 0 := ⟨h.1, h.2.1, by omega⟩
      rw [if_pos h, if_pos h']; exact Int.le_refl 1
    · rw [if_neg h]; split <;> omega
  have hWnn : ∀ a b, 0 ≤ W a b := fun a b => by
    change 0 ≤ (if G a = 1 ∧ G b = 1 ∧ 0 < P_arr A a b then (1 : Int) else 0); split <;> omega
  have hZnn : ∀ a b, 0 ≤ Z a b := fun a b => by
    change 0 ≤ (if G a = 1 ∧ G b = 1 ∧ P_arr A a b < 0 then (1 : Int) else 0); split <;> omega
  have hUnn : ∀ a b, 0 ≤ U a b := fun a b => by
    change 0 ≤ (if G a = 1 ∧ G b = 1 ∧ P_arr A a b ≠ 0 then (1 : Int) else 0); split <;> omega
  have h1 := Int.mul_le_mul (hWU s r) (hZU s u) (hZnn s u) (hUnn s r)
  have h2 := Int.mul_le_mul_of_nonneg_right h1 (hWnn r u)
  have eqL : W s r * W r u * Z s u = W s r * Z s u * W r u := by ac_rfl
  rw [eqL]; exact h2

/-- Exact integer Section 4 Cauchy closure for Proof.md.
    Here `outerV = v * ∑_{r ∈ G} ∑_{s ∈ S_r} (P_{rs} + (P^2)_{rs}/v)`. -/
theorem section4_cauchy_closure (v N L massV outerV budgetV energyV : Int)
    (hv : 0 < v) (hN : 0 < N) (hL : 1000 ≤ L)
    (hcauchy : sq (v * massV - outerV) ≤ budgetV * energyV)
    (houter : L ^ 12 * outerV ≤ N * (v * v))
    (hbudget : budgetV ≤ L ^ 4 * N * v)
    (henergy : L ^ 8 * energyV ≤ 2 * N * (v * v * v))
    (hb_nn : 0 ≤ budgetV) (he_nn : 0 ≤ energyV) :
    100 * massV ≤ N * v := by
  have hLpos : 0 < L := by omega
  have hNv2pos : 0 < N * (v * v) := Int.mul_pos hN (Int.mul_pos hv hv)
  -- Step 1: 1000 * outerV ≤ N * v^2 (since 1000 ≤ L ≤ L^12)
  have hL12_ge : 1000 ≤ L ^ 12 := by
    have hpow1 : ∀ m : Nat, 1 ≤ L ^ m := by
      intro m; induction m with
      | zero => rw [int_pow_zero]; omega
      | succ m ih =>
        rw [Int.pow_succ]
        have h1L : 1 ≤ L := by omega
        have hm := Int.mul_le_mul ih h1L (by omega) (by omega)
        simpa using hm
    have h12 : L ^ 12 = L * L ^ 11 := by
      have hp := int_pow_add L 1 11
      have h1 : L ^ 1 = L := by rw [Int.pow_succ, int_pow_zero, Int.one_mul]
      rw [h1] at hp; exact hp
    rw [h12]
    have hm := Int.mul_le_mul hL (hpow1 11) (by omega) (by omega)
    simpa using hm
  have houter_1000 : 1000 * outerV ≤ N * (v * v) := by
    by_cases ho : outerV ≤ 0
    · omega
    · have hm := Int.mul_le_mul_of_nonneg_right hL12_ge (by omega : 0 ≤ outerV)
      omega
  -- Step 2: budgetV * energyV ≤ (9 * N * v^2 / 1000)^2, i.e., 10^6 * (budgetV * energyV) ≤ 81 * (N * v^2)^2
  have hL8_pos : 0 < L ^ 8 := int_pow_pos hLpos 8
  have hbe_scaled : L ^ 4 * (budgetV * energyV) ≤ 2 * (N * (v * v)) * (N * (v * v)) := by
    have hL8_be : L ^ 8 * (budgetV * energyV) ≤ (L ^ 4 * N * v) * (2 * N * (v * v * v)) := by
      have eq1 : L ^ 8 * (budgetV * energyV) = budgetV * (L ^ 8 * energyV) := by ac_rfl
      rw [eq1]
      exact Int.mul_le_mul hbudget henergy (Int.mul_nonneg (Int.le_of_lt hL8_pos) he_nn)
        (Int.mul_nonneg (Int.mul_nonneg (int_pow_nonneg (by omega) 4) (by omega)) (by omega))
    have hL8_split : L ^ 8 = L ^ 4 * L ^ 4 := int_pow_add L 4 4
    have hL4_pos : 0 < L ^ 4 := int_pow_pos hLpos 4
    have eqL : L ^ 8 * (budgetV * energyV) = L ^ 4 * (L ^ 4 * (budgetV * energyV)) := by
      rw [hL8_split]; ac_rfl
    have eqR : (L ^ 4 * N * v) * (2 * N * (v * v * v)) =
        L ^ 4 * (2 * (N * (v * v)) * (N * (v * v))) := by ac_rfl
    rw [eqL, eqR] at hL8_be
    exact Int.le_of_mul_le_mul_left hL8_be hL4_pos
  have hL4_ge : 1000000000000 ≤ L ^ 4 := by
    have h2 : 1000000 ≤ L * L := Int.mul_le_mul hL hL (by omega) (by omega)
    have h4 : 1000000 * 1000000 ≤ (L * L) * (L * L) := Int.mul_le_mul h2 h2 (by omega) (by omega)
    have hp : L ^ 4 = (L * L) * (L * L) := by simp [Int.pow_succ]; ac_rfl
    rw [hp]; omega
  have hdiff_le : 1000 * (v * massV - outerV) ≤ 9 * (N * (v * v)) := by
    by_cases hneg : v * massV - outerV ≤ 0
    · omega
    · have hsq_le : sq (1000 * (v * massV - outerV)) ≤ sq (9 * (N * (v * v))) := by
        have h1 : sq (1000 * (v * massV - outerV)) = 1000000 * sq (v * massV - outerV) := by
          unfold sq
          have : 1000 * (v * massV - outerV) * (1000 * (v * massV - outerV)) =
              (1000 * 1000) * ((v * massV - outerV) * (v * massV - outerV)) := by ac_rfl
          rw [this]; rfl
        have h2 : 1000000 * (budgetV * energyV) ≤ L ^ 4 * (budgetV * energyV) := by
          have hbenn := Int.mul_nonneg hb_nn he_nn
          exact Int.mul_le_mul_of_nonneg_right (by omega : 1000000 ≤ L ^ 4) hbenn
        have h3 : sq (9 * (N * (v * v))) = 81 * ((N * (v * v)) * (N * (v * v))) := by
          unfold sq
          have : 9 * (N * (v * v)) * (9 * (N * (v * v))) =
              (9 * 9) * ((N * (v * v)) * (N * (v * v))) := by ac_rfl
          rw [this]; rfl
        have h4 : 2 * (N * (v * v)) * (N * (v * v)) ≤ 81 * ((N * (v * v)) * (N * (v * v))) := by
          have hnn := int_sq_nonneg (N * (v * v))
          have h2a : 2 * (N * (v * v)) * (N * (v * v)) = 2 * ((N * (v * v)) * (N * (v * v))) := by ac_rfl
          omega
        have _ := Int.mul_le_mul_of_nonneg_left hcauchy (by omega : (0 : Int) ≤ 1000000)
        omega
      -- From x^2 ≤ y^2 with y > 0, conclude x ≤ y
      by_cases hgt : 9 * (N * (v * v)) < 1000 * (v * massV - outerV)
      · have hstrict : sq (9 * (N * (v * v))) < sq (1000 * (v * massV - outerV)) := by
          unfold sq
          have hy : 0 < 9 * (N * (v * v)) := by omega
          have hx : 0 < 1000 * (v * massV - outerV) := by omega
          have hle1 := Int.mul_lt_mul_of_pos_right hgt hy
          have hle2 := Int.mul_lt_mul_of_pos_left hgt hx
          omega
        omega
      · omega
  -- Combine: 1000 * v * massV ≤ 10 * N * v^2 => 100 * massV ≤ N * v
  have hcomb : v * (100 * massV) ≤ v * (N * v) := by
    have e1 : 10 * (v * (100 * massV)) = 1000 * (v * massV - outerV) + 1000 * outerV := by
      have hm : 10 * (v * (100 * massV)) = (10 * 100) * (v * massV) := by ac_rfl
      rw [hm, Int.mul_sub]; omega
    have e2 : 10 * (v * (N * v)) = 10 * (N * (v * v)) := by ac_rfl
    omega
  exact Int.le_of_mul_le_mul_left hcomb hv

end RawCoveringArray

/-! ## Part 8: Exact Radical-Free `v`-Copy Equivalence (Appendix of Proof.md) -/

section VCopyEquivalence
variable {t m1 N v : Nat}

/-- Concatenate `v * A_IH` (m1 columns) with `v` copies of `P_TN` (`v * N` columns). -/
def U_vcopy (A_IH : Rect t m1) (P_TN : Rect t N) : Rect t (m1 + v * N) :=
  fun r idx =>
    if h : idx.val < m1 then
      (v : Int) * A_IH r ⟨idx.val, h⟩
    else
      if hN : 0 < N then
        P_TN r ⟨(idx.val - m1) % N, Nat.mod_lt _ hN⟩
      else 0

def u_vcopy (y_IH : Fin m1 → Int) (p_r : Fin N → Int) : Fin (m1 + v * N) → Int :=
  fun idx =>
    if h : idx.val < m1 then
      y_IH ⟨idx.val, h⟩
    else
      if hN : 0 < N then
        - p_r ⟨(idx.val - m1) % N, Nat.mod_lt _ hN⟩
      else 0

theorem sumInt_add_split (a b : Nat) (f : Fin (a + b) → Int) :
    sumInt (a + b) f =
      sumInt a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
      sumInt b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, sumInt, Int.add_zero]
    rfl
  | succ b ih =>
    change sumInt ((a + b) + 1) f = _
    simp only [sumInt]
    rw [ih (fun i => f i.castSucc)]
    have h1 : sumInt a (fun i => f (Fin.castSucc ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩)) =
        sumInt a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a (b + 1))⟩) :=
      sumInt_congr (fun _ => rfl)
    have h2 : sumInt b (fun j => f (Fin.castSucc ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)) =
        sumInt b (fun j => f ⟨a + j.castSucc.val, Nat.add_lt_add_left j.castSucc.isLt a⟩) :=
      sumInt_congr (fun _ => rfl)
    have hlast : f (Fin.last (a + b)) = f ⟨a + (Fin.last b).val, Nat.add_lt_add_left (Fin.last b).isLt a⟩ := rfl
    rw [h1, h2, hlast]
    omega

theorem sumInt_mul_periodic (v N : Nat) (hN : 0 < N) (g : Fin N → Int) :
    sumInt (v * N) (fun j => g ⟨j.val % N, Nat.mod_lt _ hN⟩) = (v : Int) * sumInt N g := by
  induction v with
  | zero =>
    have h0 : ∀ (a : Nat), a = 0 → sumInt a (fun j : Fin a => g ⟨j.val % N, Nat.mod_lt _ hN⟩) = 0 := by
      intro a ha; subst ha; rfl
    rw [h0 (0 * N) (Nat.zero_mul N)]; simp
  | succ v ih =>
    have hmul : (v + 1) * N = v * N + N := Nat.succ_mul v N
    have hstep : ∀ (a : Nat), a = v * N + N →
        sumInt a (fun j : Fin a => g ⟨j.val % N, Nat.mod_lt _ hN⟩) =
        sumInt (v * N) (fun j : Fin (v * N) => g ⟨j.val % N, Nat.mod_lt _ hN⟩) +
        sumInt N g := by
      intro a ha; subst ha
      rw [sumInt_add_split]
      congr 1
      apply sumInt_congr; intro j
      have hmod : (v * N + j.val) % N = j.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      have hfin : (⟨(v * N + j.val) % N, Nat.mod_lt _ hN⟩ : Fin N) = j := Fin.ext hmod
      rw [hfin]
    rw [hstep ((v + 1) * N) hmul, ih]
    have hv1 : ((v + 1 : Nat) : Int) = (v : Int) + 1 := by omega
    rw [hv1, Int.add_mul, Int.one_mul]

/-- The v-copy integer matrix preserves `K = U U^t` scaled by `v^2`. -/
theorem v_copy_K (hN : 0 < N) (A_IH : Rect t m1) (P_TN : Rect t N) (r s : Fin t) :
    mixed (U_vcopy (v := v) A_IH P_TN) (U_vcopy (v := v) A_IH P_TN) r s =
      ((v : Int) * (v : Int)) * mixed A_IH A_IH r s + (v : Int) * mixed P_TN P_TN r s := by
  unfold mixed
  rw [sumInt_add_split]
  congr 1
  · rw [← sumInt_mul_left]
    apply sumInt_congr; intro i
    unfold U_vcopy
    rw [dif_pos i.isLt, dif_pos i.isLt]
    ac_rfl
  · have h2 : (fun j : Fin (v * N) =>
        U_vcopy (v := v) A_IH P_TN r ⟨m1 + j.val, Nat.add_lt_add_left j.isLt m1⟩ *
        U_vcopy (v := v) A_IH P_TN s ⟨m1 + j.val, Nat.add_lt_add_left j.isLt m1⟩) =
        (fun j : Fin (v * N) =>
          (fun w : Fin N => P_TN r w * P_TN s w) ⟨j.val % N, Nat.mod_lt _ hN⟩) := by
      funext j
      unfold U_vcopy
      have hnot : ¬ (m1 + j.val < m1) := by omega
      rw [dif_neg hnot, dif_neg hnot, dif_pos hN, dif_pos hN]
      have hsub : m1 + j.val - m1 = j.val := Nat.add_sub_cancel_left m1 j.val
      simp only [hsub]
    rw [h2]
    exact sumInt_mul_periodic v N hN (fun w => P_TN r w * P_TN s w)

/-- The v-copy integer matrix and vector preserve `U u` scaled by `v^2`
    (since paper `u = [Y/v, -p_r/sqrt(v)]`, here `u_vcopy = [Y, -p_r]` has `v` already cleared). -/
theorem v_copy_Uu (hN : 0 < N) (A_IH : Rect t m1) (P_TN : Rect t N)
    (y_IH : Fin m1 → Int) (p_r : Fin N → Int) (r : Fin t) :
    product (U_vcopy (v := v) A_IH P_TN) (u_vcopy (v := v) y_IH p_r) r =
      (v : Int) * product A_IH y_IH r - (v : Int) * product P_TN p_r r := by
  unfold product
  rw [sumInt_add_split]
  have h1 : sumInt m1 (fun i =>
      U_vcopy (v := v) A_IH P_TN r ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m1 (v * N))⟩ *
      u_vcopy (v := v) y_IH p_r ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m1 (v * N))⟩) =
      (v : Int) * sumInt m1 (fun i => A_IH r i * y_IH i) := by
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro i
    unfold U_vcopy u_vcopy
    rw [dif_pos i.isLt, dif_pos i.isLt]
    ac_rfl
  have h2 : sumInt (v * N) (fun j =>
      U_vcopy (v := v) A_IH P_TN r ⟨m1 + j.val, Nat.add_lt_add_left j.isLt m1⟩ *
      u_vcopy (v := v) y_IH p_r ⟨m1 + j.val, Nat.add_lt_add_left j.isLt m1⟩) =
      - ((v : Int) * sumInt N (fun w => P_TN r w * p_r w)) := by
    have hfn : (fun j : Fin (v * N) =>
        U_vcopy (v := v) A_IH P_TN r ⟨m1 + j.val, Nat.add_lt_add_left j.isLt m1⟩ *
        u_vcopy (v := v) y_IH p_r ⟨m1 + j.val, Nat.add_lt_add_left j.isLt m1⟩) =
        (fun j : Fin (v * N) =>
          (fun w : Fin N => -(P_TN r w * p_r w)) ⟨j.val % N, Nat.mod_lt _ hN⟩) := by
      funext j
      unfold U_vcopy u_vcopy
      have hnot : ¬ (m1 + j.val < m1) := by omega
      rw [dif_neg hnot, dif_neg hnot, dif_pos hN, dif_pos hN]
      have hsub : m1 + j.val - m1 = j.val := Nat.add_sub_cancel_left m1 j.val
      simp only [hsub, Int.mul_neg]
    rw [hfn, sumInt_mul_periodic v N hN (fun w => -(P_TN r w * p_r w)), sumInt_neg, Int.mul_neg]
  rw [h1, h2]; omega

/-- The v-copy integer vector preserves `||u||^2` scaled by `v^2`. -/
theorem v_copy_norm2_u (hN : 0 < N) (y_IH : Fin m1 → Int) (p_r : Fin N → Int) :
    norm2 (u_vcopy (v := v) y_IH p_r) = norm2 y_IH + (v : Int) * norm2 p_r := by
  unfold norm2
  rw [sumInt_add_split]
  congr 1
  · apply sumInt_congr; intro i
    unfold u_vcopy; rw [dif_pos i.isLt]
  · have hfn : (fun j : Fin (v * N) =>
        sq (u_vcopy (v := v) y_IH p_r ⟨m1 + j.val, Nat.add_lt_add_left j.isLt m1⟩)) =
        (fun j : Fin (v * N) =>
          (fun w : Fin N => sq (p_r w)) ⟨j.val % N, Nat.mod_lt _ hN⟩) := by
      funext j
      unfold u_vcopy sq
      have hnot : ¬ (m1 + j.val < m1) := by omega
      rw [dif_neg hnot, dif_pos hN]
      have hsub : m1 + j.val - m1 = j.val := Nat.add_sub_cancel_left m1 j.val
      simp only [hsub, Int.neg_mul_neg]
    rw [hfn]
    exact sumInt_mul_periodic v N hN (fun w => sq (p_r w))

end VCopyEquivalence

end DivClasses
