import DivGram

/-!
Core Lean 4.9.0. Squared gain estimate for one refinement.
D is an integer multiple of a contractive difference of nested averaging
projections. No normalized vectors, real numbers or division are used.
-/
namespace DivAveraging
open DivCounting
set_option maxHeartbeats 1600000
variable {t b : Nat}

def pair (A B : Rect t b) : Int := sumInt t (fun i => sumInt b
    (fun j => A i j * B i j))

theorem pair_cauchy (A B : Rect t b) :
    sq (pair A B) ≤ rowEnergy A * rowEnergy B := by
  have scalar : ∀ a b c d : Int,
      2 * ((a*b)*(c*d)) ≤ sq a * sq d + sq b * sq c := by
    intro a b c d
    have h := int_sq_nonneg (a*d-b*c)
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,
      show a*d*(a*d)=a*a*(d*d) by ac_rfl,
      show b*c*(b*c)=b*b*(c*c) by ac_rfl,
      show a*d*(b*c)=a*b*(c*d) by ac_rfl,
      show b*c*(a*d)=a*b*(c*d) by ac_rfl] at h
    unfold sq
    omega
  have h := sumInt_mono (fun i => sumInt_mono (fun j =>
    sumInt_mono (fun k => sumInt_mono (fun l =>
      scalar (A i j) (B i j) (A k l) (B k l)))))
  simp only [sumInt_add,sumInt_mul_left,sumInt_mul_right] at h
  unfold rowEnergy norm2 pair sq
  rw [Int.mul_comm (sumInt t (fun i => sumInt b (fun j => sq (B i j))))
      (sumInt t (fun i => sumInt b (fun j => sq (A i j))))] at h
  unfold sq at h
  omega

def outer (u : Fin b → Int) : Mat b := fun x y => u x * u y
def product (A : Rect t b) (u : Fin b → Int) : Fin t → Int :=
  fun i => sumInt b (fun j => A i j * u j)

theorem outer_sq (u : Fin b → Int) : rowEnergy (outer u) = sq (norm2 u) := by
  unfold rowEnergy norm2 outer
  rw [expand_sq]
  apply sumInt_congr; intro i
  apply sumInt_congr; intro j
  unfold sq; ac_rfl

theorem product_sq (A : Rect t b) (u : Fin b → Int) :
    norm2 (product A u) = pair (c_inc A) (outer u) := by
  unfold norm2 product pair c_inc outer
  simp only [expand_sq]
  rw [sumInt_swap]
  apply sumInt_congr; intro i
  rw [sumInt_swap]
  apply sumInt_congr; intro j
  rw [← sumInt_mul_right]
  apply sumInt_congr; intro k
  ac_rfl

theorem product_fourth (A : Rect t b) (u : Fin b → Int) :
    sq (norm2 (product A u)) ≤ rowEnergy (mixed A A) * sq (norm2 u) := by
  have h := pair_cauchy (c_inc A) (outer u)
  rw [outer_sq] at h
  rw [product_sq,gram_identity]
  exact h

theorem product_cols (D : Mat t) (A : Rect t b) (u : Fin b → Int) :
    product (cols D A) u = act D (product A u) := by
  funext i
  unfold product cols act
  simp only [← sumInt_mul_right,← sumInt_mul_left]
  rw [sumInt_swap]
  apply sumInt_congr; intro j
  apply sumInt_congr; intro k
  ac_rfl

theorem refinement_gain (n : Int) (D : Mat t)
    (contract : ∀ a, norm2 (act D a) ≤ sq n * norm2 a)
    (U : Rect t b) (u : Fin b → Int) :
    sq (norm2 (act D (product U u))) ≤
      sq n * rowEnergy (rows D (mixed U U)) * sq (norm2 u) := by
  have h := product_fourth (cols D U) u
  rw [product_cols] at h
  have h1 := sumInt_mono (fun i => contract (mixed (cols D U) U i))
  rw [sumInt_mul_left] at h1
  change rowEnergy (rows D (mixed (cols D U) U)) ≤
      sq n * rowEnergy (mixed (cols D U) U) at h1
  rw [rows_mixed] at h1
  have hs : rowEnergy (mixed (cols D U) U) = rowEnergy (rows D (mixed U U)) := by
    rw [rows_mixed]
    unfold rowEnergy norm2 mixed
    rw [sumInt_swap]
    apply sumInt_congr; intro i
    apply sumInt_congr; intro j
    apply congrArg sq
    apply sumInt_congr; intro x
    exact Int.mul_comm _ _
  rw [hs] at h1
  exact Int.le_trans h (Int.mul_le_mul_of_nonneg_right h1 (sq_pos _))

def diff (Q P : Mat t) : Mat t := fun i j => Q i j - P i j

theorem compatible (n : Int) (P Q : Mat t)
    (same : ∀ i j, Q i j ≠ 0 → P i = P j)
    (sym : ∀ i j, Q i j = Q j i)
    (sums : ∀ i, sumInt t (Q i) = n) (a : Fin t → Int) :
    sumInt t (fun i => act P a i * act Q a i) =
      sumInt t (fun i => n * (act P a i * a i)) := by
  have hr : ∀ i, act P a i * act Q a i =
      sumInt t (fun j => Q i j * (act P a j * a j)) := by
    intro i
    unfold act
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro j
    by_cases hz : Q i j = 0
    · simp [hz]
    · rw [same i j hz]; ac_rfl
  rw [sumInt_congr hr, sumInt_swap]
  apply sumInt_congr; intro i
  rw [sumInt_mul_right, sumInt_congr (fun j => sym j i), sums]

structure Classes (n : Int) (P : Mat t) : Prop where
  sym : ∀ i j, P i j = P j i
  same : ∀ i j, P i j ≠ 0 → P i = P j
  sums : ∀ i, sumInt t (P i) = n

variable {n : Int} {P Q : Mat t}

theorem nested_norm (p : Classes n P) (q : Classes n Q)
    (refines : ∀ i j, Q i j ≠ 0 → P i = P j) (a : Fin t → Int) :
    norm2 (act (diff Q P) a) = norm2 (act Q a) - norm2 (act P a) := by
  have hc := (compatible n P Q refines q.sym q.sums a).trans
    (compatible n P P p.same p.sym p.sums a).symm
  have he : ∀ i, sq (act (diff Q P) a i) =
      sq (act Q a i) + sq (act P a i) - 2 * (act P a i * act Q a i) := by
    intro i
    have hz : act (diff Q P) a i = act Q a i - act P a i := by
      simp only [act, diff, Int.sub_mul, sumInt_sub]
    rw [hz]
    unfold sq
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (act Q a i) (act P a i)]
    omega
  unfold norm2
  rw [sumInt_congr he, sumInt_sub, sumInt_add, sumInt_mul_left, hc]
  unfold sq
  omega

theorem nested_gain (p : Classes n P) (q : Classes n Q)
    (refines : ∀ i j, Q i j ≠ 0 → P i = P j) (U : Rect t b) (u : Fin b → Int) :
    sq (norm2 (act (diff Q P) (product U u))) ≤
      sq n * (rowEnergy (rows Q (mixed U U)) - rowEnergy (rows P (mixed U U))) *
        sq (norm2 u) := by
  have contract : ∀ a, norm2 (act (diff Q P) a) ≤ sq n * norm2 a := by
    intro a
    have h := split_of_classes n Q q.sym q.same q.sums a
    have h1 := norm_pos (act (complement n Q) a)
    have h2 := norm_pos (act P a)
    rw [nested_norm p q refines]
    omega
  have h := refinement_gain n (diff Q P) contract U u
  have he : ∀ A : Mat t, rowEnergy (rows (diff Q P) A) =
      rowEnergy (rows Q A) - rowEnergy (rows P A) := by
    intro A
    unfold rowEnergy rows
    rw [← sumInt_sub]
    exact sumInt_congr (fun i => nested_norm p q refines (A i))
  rw [he] at h
  exact h

end DivAveraging
