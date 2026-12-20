import DivCounting

/-!
Core Lean 4.9.0. The comparison (10)-(11) of Proof.md.
Q and R stand for a common integer multiple n of the two complementary projections.
Only positivity of Q and the scaled Pythagorean identity are needed.
-/
namespace DivAveraging
open DivCounting
set_option maxHeartbeats 1600000
variable {t b : Nat}

abbrev Rect (m n : Nat) := Fin m → Fin n → Int
def sq (x : Int) := x*x
def norm2 {m : Nat} (a : Fin m → Int) := sumInt m (fun i => sq (a i))
def total {m n : Nat} (A : Rect m n) := sumInt m (fun i => sumInt n (A i))
def rowEnergy {m n : Nat} (A : Rect m n) := sumInt m (fun i => norm2 (A i))
def act (P : Mat t) (a : Fin t → Int) (r : Fin t) :=
  sumInt t (fun s => P r s * a s)
def rows (P : Mat t) (A : Mat t) : Mat t := fun i => act P (A i)
def cols (P : Mat t) (A : Rect t b) : Rect t b :=
  fun i x => act P (fun r => A r x) i
def mixed (A B : Rect t b) : Mat t := fun r s =>
  sumInt b (fun x => A r x * B s x)

def Split (n : Int) (Q R : Mat t) :=
  ∀ a : Fin t → Int, norm2 (act Q a) + norm2 (act R a) = sq n * norm2 a

theorem sq_pos (a : Int) : 0 ≤ sq a := int_sq_nonneg a
theorem norm_pos {m : Nat} (a : Fin m → Int) : 0 ≤ norm2 a :=
  sumInt_nonneg (fun i => sq_pos (a i))

theorem rows_mixed (R : Mat t) (A B : Rect t b) :
    rows R (mixed A B) = mixed A (cols R B) := by
  funext i j
  unfold rows act mixed cols
  simp only [← sumInt_mul_left]
  rw [sumInt_swap]
  apply sumInt_congr; intro x
  unfold act
  rw [← sumInt_mul_left]
  apply sumInt_congr; intro k; ac_rfl

theorem expand_sq {m : Nat} (a : Fin m → Int) :
    sq (sumInt m a) = sumInt m (fun i => sumInt m (fun j => a i * a j)) := by
  simp only [sq, sumInt_mul_left, sumInt_mul_right]

theorem gram_identity (A : Rect t b) :
    rowEnergy (mixed A A) = sumInt b (fun x => sumInt b (fun y => sq (c_inc A x y))) := by
  unfold rowEnergy norm2 mixed c_inc
  simp only [expand_sq]
  rw [sumInt_congr (fun i => sumInt_swap t b
    (fun j x => sumInt b (fun y => A i x * A j x * (A i y * A j y))))]
  rw [sumInt_swap]
  apply sumInt_congr; intro x
  rw [sumInt_congr (fun i => sumInt_swap t b
    (fun j y => A i x * A j x * (A i y * A j y)))]
  rw [sumInt_swap]
  apply sumInt_congr; intro y
  apply sumInt_congr; intro i
  apply sumInt_congr; intro j
  ac_rfl

theorem gram_diag (A : Rect t b) :
    sumInt b (fun x => sq (norm2 (fun r => A r x))) ≤ rowEnergy (mixed A A) := by
  rw [gram_identity]
  apply sumInt_mono; intro x
  change sq (c_inc A x x) ≤ _
  rw [← sumInt_delta_sym x (fun y => sq (c_inc A x y))]
  apply sumInt_mono; intro y
  split
  · exact Int.le_refl _
  · exact sq_pos _

theorem rows_split {n : Int} {Q R : Mat t} (h : Split n Q R) (A : Mat t) :
    rowEnergy (rows Q A) + rowEnergy (rows R A) = sq n * rowEnergy A := by
  unfold rowEnergy rows
  rw [← sumInt_add, ← sumInt_mul_left]
  exact sumInt_congr (fun i => h (A i))

theorem cols_split {n : Int} {Q R : Mat t} (h : Split n Q R)
    (A : Rect t b) (hA : ∀ r x, A r x = 0 ∨ A r x = 1) (x : Fin b) :
    norm2 (fun r => cols Q A r x) + norm2 (fun r => cols R A r x) =
      sq n * d_inc A x := by
  have h1 : norm2 (fun r => A r x) = d_inc A x := by
    apply sumInt_congr; intro i
    rcases hA i x with hv | hv <;> simp [sq,hv]
  rw [← h1]
  exact h (fun r => A r x)

theorem diag_price {u w d D k : Int} (h : u+w=k*d) (hd : d ≤ D)
    (hu : 0 ≤ u) (hk : 0 ≤ k) :
    k * (k * sq d) ≤ sq w + k * (2 * D * u) := by
  have h1 := int_sq_nonneg u
  have h2 := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right hd hu) hk
  have h3 : w*w = k * (k * (d*d)) - k * (d*u) - k * (d*u) + u*u := by
    have he : w = k*d-u := by omega
    rw [he, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    rw [show k*d*(k*d) = k*(k*(d*d)) by ac_rfl,
        show k*d*u = k*(d*u) by ac_rfl,
        show u*(k*d) = k*(d*u) by ac_rfl]
    omega
  unfold sq
  rw [show k*(2*D*u) = 2*(k*(D*u)) by ac_rfl]
  omega

theorem lower {n : Int} {Q R : Mat t} (h : Split n Q R) (hn : 0 < sq n)
    (A : Rect t b) (hA : ∀ r x, A r x = 0 ∨ A r x = 1)
    (D : Int) (hd : ∀ x, d_inc A x ≤ D) :
    sq n * total (mixed A A) ≤ rowEnergy (rows R (mixed A A)) +
      2*D * rowEnergy (cols Q A) := by
  have h1 := sumInt_mono (fun x => diag_price (cols_split h A hA x)
    (hd x) (norm_pos _) (sq_pos n))
  simp only [sumInt_mul_left, sumInt_add] at h1
  have h2 := gram_diag (cols R A)
  have h3 := rows_split h (mixed (cols R A) A)
  rw [rows_mixed R] at h3
  have h4 : 0 ≤ rowEnergy (rows Q (mixed (cols R A) A)) :=
    sumInt_nonneg (fun _ => norm_pos _)
  have h5 : rowEnergy (mixed (cols R A) A) = rowEnergy (rows R (mixed A A)) := by
    rw [rows_mixed]
    unfold rowEnergy norm2 mixed
    rw [sumInt_swap]
    apply sumInt_congr; intro i
    apply sumInt_congr; intro j
    apply congrArg sq
    apply sumInt_congr; intro x
    exact Int.mul_comm _ _
  rw [h5] at h3
  have h6 : sumInt b (fun x => norm2 (fun r => cols Q A r x)) =
      rowEnergy (cols Q A) := sumInt_swap b t (fun x r => sq (cols Q A r x))
  have h7 : sumInt b (fun x => sq (d_inc A x)) = total (mixed A A) := U2_eq_sum_j A
  rw [h6,h7] at h1
  apply Int.le_of_mul_le_mul_left _ hn
  rw [Int.mul_add]
  omega

theorem ordered_sq (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sq a + sq b ≤ sq (a+b) := by
  unfold sq
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have h1 := Int.mul_nonneg ha hb
  have h2 := Int.mul_nonneg hb ha
  omega

theorem projected_add_le (Q B C : Mat t) (hp : ∀ i j, 0 ≤ Q i j)
    (hb : ∀ i j, 0 ≤ B i j) (hc : ∀ i j, 0 ≤ C i j) :
    rowEnergy (rows Q B) + rowEnergy (rows Q C) ≤
      rowEnergy (rows Q (fun i j => B i j + C i j)) := by
  unfold rowEnergy norm2 rows act
  rw [← sumInt_add]
  apply sumInt_mono; intro i
  rw [← sumInt_add]
  apply sumInt_mono; intro j
  simp only [Int.mul_add, sumInt_add]
  exact ordered_sq _ _ (sumInt_nonneg (fun k => Int.mul_nonneg (hp j k) (hb i k)))
    (sumInt_nonneg (fun k => Int.mul_nonneg (hp j k) (hc i k)))

theorem upper {n : Int} {Q R : Mat t} (h : Split n Q R)
    (hp : ∀ i j, 0 ≤ Q i j) (B C : Mat t)
    (hb : ∀ i j, B i j = 0 ∨ B i j = 1) (hc : ∀ i j, 0 ≤ C i j)
    (hd : ∀ i j, B i j * C i j = 0) :
    rowEnergy (rows R (fun i j => B i j + C i j)) + rowEnergy (rows Q B) ≤
      sq n * total B + rowEnergy (rows R C) := by
  have hz : ∀ i j, 0 ≤ B i j := by
    intro i j
    rcases hb i j with hv | hv <;> omega
  have h1 := projected_add_le Q B C hp hz hc
  have h2 := rows_split h (fun i j => B i j + C i j)
  have h3 := rows_split h C
  have h4 : rowEnergy (fun i j => B i j + C i j) = total B + rowEnergy C := by
    unfold rowEnergy total norm2
    rw [← sumInt_add]
    apply sumInt_congr; intro i
    rw [← sumInt_add]
    apply sumInt_congr; intro j
    have he := hd i j
    rcases hb i j with hv | hv
    · simp [hv]
    · rw [hv, Int.one_mul] at he
      simp [hv,he,sq]
  rw [h4,Int.mul_add] at h2
  omega

/-- The finite inequality giving (11), before inserting approximation and degree bounds. -/
theorem projected_gram {n : Int} {Q R : Mat t} (h : Split n Q R)
    (hn : 0 < sq n) (hp : ∀ i j, 0 ≤ Q i j)
    (A : Rect t b) (hA : ∀ r x, A r x = 0 ∨ A r x = 1)
    (D : Int) (hd : ∀ x, d_inc A x ≤ D)
    (B C : Mat t) (he : mixed A A = fun i j => B i j + C i j)
    (hb : ∀ i j, B i j = 0 ∨ B i j = 1) (hc : ∀ i j, 0 ≤ C i j)
    (hdis : ∀ i j, B i j * C i j = 0) :
    sq n * total C + rowEnergy (rows Q B) ≤
      rowEnergy (rows R C) + 2*D * rowEnergy (cols Q A) := by
  have lo := lower h hn A hA D hd
  have hi := upper h hp B C hb hc hdis
  have hsum : total (mixed A A) = total B + total C := by
    rw [he]
    simp only [total, sumInt_add]
  rw [hsum,Int.mul_add,he] at lo
  omega

def complement (n : Int) (Q : Mat t) : Mat t :=
  fun i j => (if i = j then n else 0) - Q i j

theorem residual (n : Int) (Q : Mat t) (a : Fin t → Int) (i : Fin t) :
    act (complement n Q) a i = n * a i - act Q a i := by
  unfold act complement
  simp only [Int.sub_mul, sumInt_sub]
  have ht : ∀ j, (if i = j then n else 0) * a j =
      (if i = j then n * a j else 0) := by
    intro j
    split <;> simp
  rw [sumInt_congr ht, sumInt_delta_sym]

theorem split_of_classes (n : Int) (Q : Mat t)
    (sym : ∀ i j, Q i j = Q j i)
    (same : ∀ i j, Q i j ≠ 0 → Q i = Q j)
    (massQ : ∀ i, sumInt t (Q i) = n) :
    Split n Q (complement n Q) := by
  intro a
  have he : sumInt t (fun i => sq (act Q a i)) =
      sumInt t (fun i => n * a i * act Q a i) := by
    have hrow : ∀ i, sq (act Q a i) =
        sumInt t (fun j => Q i j * (a j * act Q a j)) := by
      intro i
      unfold sq
      conv => lhs; lhs; unfold act
      rw [← sumInt_mul_right]
      apply sumInt_congr; intro j
      by_cases hz : Q i j = 0
      · simp [hz]
      · have eq : act Q a i = act Q a j := by unfold act; rw [same i j hz]
        rw [eq,Int.mul_assoc]
    rw [sumInt_congr hrow, sumInt_swap]
    apply sumInt_congr; intro j
    rw [sumInt_mul_right,sumInt_congr (fun i => sym i j)]
    rw [massQ,Int.mul_assoc]
  have hr : ∀ i, sq (act (complement n Q) a i) =
      sq n * sq (a i) + sq (act Q a i) - 2 * (n * a i * act Q a i) := by
    intro i
    rw [residual]
    unfold sq
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub,
        show n*a i*(n*a i) = n*n*(a i*a i) by ac_rfl,
        show act Q a i*(n*a i) = n*a i*act Q a i by ac_rfl]
    omega
  unfold norm2
  rw [sumInt_congr hr, sumInt_sub, sumInt_add, sumInt_mul_left, sumInt_mul_left 2, he]
  omega

theorem partition_gram (n : Int) (Q : Mat t) (hn : 0 < sq n)
    (sym : ∀ i j, Q i j = Q j i)
    (same : ∀ i j, Q i j ≠ 0 → Q i = Q j)
    (massQ : ∀ i, sumInt t (Q i) = n) (hp : ∀ i j, 0 ≤ Q i j)
    (A : Rect t b) (hA : ∀ r x, A r x = 0 ∨ A r x = 1)
    (D : Int) (hd : ∀ x, d_inc A x ≤ D)
    (B C : Mat t) (he : mixed A A = fun i j => B i j + C i j)
    (hb : ∀ i j, B i j = 0 ∨ B i j = 1) (hc : ∀ i j, 0 ≤ C i j)
    (hdis : ∀ i j, B i j * C i j = 0) :
    sq n * total C + rowEnergy (rows Q B) ≤
      rowEnergy (rows (complement n Q) C) + 2*D * rowEnergy (cols Q A) :=
  projected_gram (split_of_classes n Q sym same massQ) hn hp A hA D hd B C he hb hc hdis

end DivAveraging
