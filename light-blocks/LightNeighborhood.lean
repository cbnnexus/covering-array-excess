import Lean

/-!
Finite sums and incidence counts for a single neighborhood.
The light-block argument uses the local moment estimate. The auxiliary
conditional obstruction at the end is independent of the main theorem.
-/
namespace Neighborhood
set_option maxHeartbeats 800000
def S : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => S n (fun i => f i.castSucc) + f (Fin.last n)

theorem plus (n : Nat) (f g : Fin n → Nat) :
    S n (fun i => f i + g i) = S n f + S n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [S, ih]; omega

theorem left (n c : Nat) (f : Fin n → Nat) :
    S n (fun i => c * f i) = c * S n f := by
  induction n with
  | zero => simp [S]
  | succ n ih => simp only [S, ih, Nat.mul_add]

theorem right (n c : Nat) (f : Fin n → Nat) :
    S n (fun i => f i * c) = S n f * c := by
  induction n with
  | zero => simp [S]
  | succ n ih => simp only [S, ih, Nat.add_mul]

theorem const (n c : Nat) : S n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [S]
  | succ n ih => simp only [S, ih, Nat.succ_mul]

theorem mono {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    S n f ≤ S n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem eqS {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    S n f = S n g :=
  Nat.le_antisymm (mono fun i => Nat.le_of_eq (h i)) (mono fun i => Nat.le_of_eq (h i).symm)

theorem swap (n m : Nat) (f : Fin n → Fin m → Nat) :
    S n (fun i => S m (f i)) = S m (fun j => S n (fun i => f i j)) := by
  induction n with
  | zero => simp [S, const]
  | succ n ih => simp only [S, ih, plus]

theorem twice (a b : Nat) : 2*a*b ≤ a*a+b*b := by
  rcases Nat.le_total a b with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm d a,Nat.mul_assoc,Nat.two_mul]
    have := Nat.zero_le (d*d)
    omega
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm d b,Nat.mul_assoc,Nat.two_mul]
    have := Nat.zero_le (d*d)
    omega

theorem cs (n : Nat) (f : Fin n → Nat) :
    S n f * S n f ≤ n * S n (fun i => f i * f i) := by
  have h := mono fun i => mono fun j => twice (f i) (f j)
  simp only [left, right, plus, const] at h
  simp only [Nat.mul_left_comm (f _) n, left, Nat.mul_assoc] at h
  change 2*(S n f*S n f) ≤ n*S n (fun i => f i*f i)+n*S n (fun i => f i*f i) at h
  omega

variable {l b : Nat}
abbrev Inc (l b : Nat) := Fin l → Fin b → Nat
def d (A : Inc l b) (x : Fin b) := S l fun i => A i x
def pairs (A : Inc l b) (x y : Fin b) := S l fun i => A i x * A i y
def off (A : Inc l b) (x y : Fin b) := if x = y then 0 else pairs A x y
def U (A : Inc l b) := S b fun x => d A x * d A x
def C (A : Inc l b) := S b fun x => S b fun y => off A x y * off A x y
def score (A : Inc l b) (i : Fin l) := S b fun x => A i x * d A x

theorem total (A : Inc l b) : S l (score A) = U A := by
  unfold score U
  rw [swap]
  simp only [right,d]

theorem square (A : Inc l b) :
    S l (fun i => score A i * score A i) =
      S b (fun x => S b fun y => pairs A x y * (d A x * d A y)) := by
  have per : ∀ i, score A i * score A i =
      S b (fun x => S b fun y => (A i x * A i y) * (d A x * d A y)) := by
    intro i
    unfold score
    rw [← right]
    apply eqS
    intro x
    rw [← left]
    apply eqS
    intro y
    ac_rfl
  rw [eqS per,swap]
  apply eqS
  intro x
  rw [swap]
  simp only [right,pairs]

theorem single {n m : Nat} (f : Fin n → Nat) (cap : ∀ i, f i ≤ m)
    (one : ∀ i j, f i ≠ 0 → f j ≠ 0 → i = j) : S n f ≤ m := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [S]
    by_cases h : f (Fin.last n) = 0
    · rw [h,Nat.add_zero]
      apply ih _ (fun i => cap i.castSucc)
      intro i j hi hj
      exact Fin.ext (congrArg (@Fin.val (n+1)) (one i.castSucc j.castSucc hi hj))
    · have z : ∀ i : Fin n, f i.castSucc = 0 := by
        intro i
        apply Classical.byContradiction
        intro hi
        have he : i.val = n := congrArg Fin.val (one i.castSucc (Fin.last n) hi h)
        omega
      rw [eqS z,const,Nat.mul_zero,Nat.zero_add]
      exact cap _

def diag (A : Inc l b) (x y : Fin b) :=
  if x = y then d A x * (d A x * d A x) else 0

theorem terms (v : Nat) (A : Inc l b) (bin : ∀ i x, A i x ≤ 1) (x y : Fin b) :
    (2*v)*(pairs A x y * (d A x * d A y)) ≤
    v*v*(off A x y * off A x y) + (d A x*d A x)*(d A y*d A y) +
    (2*v)*diag A x y := by
  by_cases h : x=y
  · subst y
    have he : pairs A x x = d A x := by
      apply eqS
      intro i
      have hx := bin i x
      rcases (show A i x = 0 ∨ A i x = 1 by omega) with t|t <;> simp [t]
    rw [he,diag,if_pos rfl]
    exact Nat.le_add_left _ _
  · rw [diag,if_neg h,Nat.mul_zero,Nat.add_zero,off,if_neg h]
    have aux := twice (v*pairs A x y) (d A x*d A y)
    calc
      _ = 2*(v*pairs A x y)*(d A x*d A y) := by ac_rfl
      _ ≤ _ := aux
      _ = _ := by ac_rfl

theorem moment (v : Nat) (A : Inc l b) (bin : ∀ i x, A i x ≤ 1)
    (cap : ∀ x, 125*d A x ≤ 2*v) :
    125*((2*v)*S l (fun i => score A i * score A i)) ≤
      125*(v*v*C A + U A*U A) + 4*(v*v*U A) := by
  have hd : ∀ x, 125*S b (diag A x) ≤ 2*v*(d A x*d A x) := by
    intro x
    have h : S b (diag A x) ≤ d A x*(d A x*d A x) := by
      apply single
      · intro i; unfold diag; split <;> first | exact Nat.le_refl _ | exact Nat.zero_le _
      · intro i j hi hj
        by_cases he : x=i
        · by_cases hf : x=j
          · exact he.symm.trans hf
          · simp [diag,hf] at hj
        · simp [diag,he] at hi
    exact Nat.le_trans (Nat.mul_le_mul_left _ h) (by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (cap x))
  have hh := mono hd
  simp only [left] at hh
  have ht := mono fun x => mono fun y => terms v A bin x y
  simp only [plus,left,right] at ht
  rw [square]
  apply Nat.le_trans (Nat.mul_le_mul_left 125 ht)
  rw [Nat.mul_add 125]
  apply Nat.add_le_add_left
  have hz := Nat.mul_le_mul_left (2*v) hh
  unfold U
  calc
    _ = (2*v)*(125*S b (fun x => S b (diag A x))) := by ac_rfl
    _ ≤ _ := hz
    _ = _ := by rw [show 4=2*2 by rfl]; ac_rfl

theorem row_bound {v : Nat} (hv : 0 < v) (A : Inc l b)
    (bin : ∀ i x, A i x ≤ 1) (cap : ∀ x, 125*d A x ≤ 2*v)
    (degree : 25*l ≤ 26*v) :
    6600*U A ≤ 3250*C A + 3800*(v*v) := by
  let R := S l (fun i => score A i * score A i)
  have h := cs l (score A)
  rw [total] at h
  have h1 : 25*(U A*U A) ≤ 26*(v*R) := by
    apply Nat.le_trans (Nat.mul_le_mul_left 25 h)
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ degree
  have h2 := moment v A bin cap
  change 125*(2*v*R) ≤ _ at h2
  rw [Nat.mul_assoc 2 v R,Nat.mul_add 125] at h2
  have main : 3000*(U A*U A) ≤ 3250*(v*v*C A)+104*(v*v*U A) := by omega
  have t := twice (9*(v*v)) (8*U A)
  rw [show 2*(9*(v*v))*(8*U A)=144*(v*v*U A) by
        rw [show 144=2*9*8 by rfl]; ac_rfl,
      show 9*(v*v)*(9*(v*v))=81*(v*v*(v*v)) by
        rw [show 81=9*9 by rfl]; ac_rfl,
      show 8*U A*(8*U A)=64*(U A*U A) by
        rw [show 64=8*8 by rfl]; ac_rfl] at t
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hv hv)
  rw [Nat.mul_add,Nat.mul_left_comm (v*v) 6600,Nat.mul_left_comm (v*v) 3250,
      Nat.mul_left_comm (v*v) 3800]
  have := Nat.zero_le (v*v*U A)
  have := Nat.zero_le (v*v*(v*v))
  omega


/- Double-count the ordered pairs of distinct blocks shared by neighbors. -/
def meet (A : Inc l b) (i j : Fin l) := S b fun x => A i x * A j x

theorem oneIndex {n : Nat} (x : Fin n) (f : Fin n → Nat) :
    S n (fun y => if x = y then f y else 0) = f x := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    rw [S]
    by_cases h : x = Fin.last n
    · subst x
      have z : ∀ i : Fin n, (if Fin.last n = i.castSucc then f i.castSucc else 0) = 0 := by
        intro i
        apply if_neg
        intro he
        have hv : n = i.val := congrArg Fin.val he
        omega
      rw [eqS z, const, Nat.mul_zero, Nat.zero_add, if_pos rfl]
    · have hx : x.val < n := by
        have hne : x.val ≠ n := fun e => h (Fin.ext e)
        omega
      let a : Fin n := ⟨x.val,hx⟩
      have ha : x = a.castSucc := Fin.ext rfl
      rw [if_neg h, Nat.add_zero, ha]
      have hh : ∀ i : Fin n,
          (if a.castSucc = i.castSucc then f i.castSucc else 0) =
          (if a = i then f i.castSucc else 0) := by
        intro i
        by_cases he : a = i
        · subst i; simp
        · have hn : a.castSucc ≠ i.castSucc :=
            fun eq => he (Fin.ext (congrArg (@Fin.val (n+1)) eq))
          simp [he,hn]
      rw [eqS hh]
      exact ih a (fun i => f i.castSucc)


theorem productSum (n : Nat) (f : Fin n → Nat) :
    S n f*S n f = S n (fun i => S n fun j => f i*f j) := by
  rw [← right]
  exact eqS (fun i => (left n (f i) f).symm)

theorem rowPairs (f : Fin b → Nat) (bin : ∀ x, f x ≤ 1) :
    S b (fun x => S b fun y => if x = y then 0 else f x*f y) =
    S b f * (S b f - 1) := by
  have eq : S b (fun x => S b fun y => if x = y then 0 else f x*f y) + S b f =
      S b f * S b f := by
    rw [productSum, ← plus]
    apply eqS
    intro x
    conv => lhs; rhs; rw [← oneIndex x f]
    rw [← plus]
    apply eqS
    intro y
    by_cases h : x = y
    · subst y
      have hx := bin x
      rcases (show f x = 0 ∨ f x = 1 by omega) with he|he <;> simp [he]
    · simp [h]
  cases he : S b f with
  | zero => simp [he] at eq; simp [eq]
  | succ m =>
    rw [he, Nat.mul_succ] at eq
    exact Nat.add_right_cancel eq

theorem count_identity (A : Inc l b) (bin : ∀ i x, A i x ≤ 1) :
    C A = S l (fun i => S l fun j => meet A i j * (meet A i j - 1)) := by
  let F := fun (x y : Fin b) (i j : Fin l) =>
    if x = y then 0 else (A i x*A j x)*(A i y*A j y)
  have expand : ∀ x y, off A x y*off A x y =
      S l (fun i => S l fun j => F x y i j) := by
    intro x y
    by_cases he : x = y
    · simp [off, F, he, const]
    · rw [off, if_neg he, pairs, productSum]
      apply eqS
      intro i
      apply eqS
      intro j
      dsimp only [F]
      rw [if_neg he]
      ac_rfl
  unfold C
  rw [eqS (fun x => eqS (expand x))]
  have step : ∀ x, S b (fun y => S l (fun i => S l (fun j => F x y i j))) =
      S l (fun i => S l (fun j => S b (fun y => F x y i j))) := by
    intro x
    rw [swap]
    apply eqS
    intro i
    rw [swap]
  rw [eqS step, swap]
  apply eqS
  intro i
  rw [swap]
  apply eqS
  intro j
  apply rowPairs (fun x => A i x * A j x)
  intro x
  exact Nat.mul_le_mul (bin i x) (bin j x)

theorem obstruction {N v : Nat} (hN : 0 < N) (hv : 0 < v)
    (A : Fin N → Inc l b) (bin : ∀ r i x, A r i x ≤ 1)
    (cap : ∀ r x, 125*d (A r) x ≤ 2*v) (degree : 25*l ≤ 26*v)
    (tri : Nat)
    (count : 1000*S N (fun r => C (A r)) ≤ 2000*tri + N*(v*v))
    (lower : 70*(N*(v*v))+100*tri ≤ 100*S N (fun r => U (A r))) :
    False := by
  have ht := mono fun r => row_bound hv (A r) (bin r) (cap r) degree
  simp only [plus,left,const] at ht
  rw [Nat.mul_left_comm v N] at ht
  have := Nat.mul_pos hN (Nat.mul_pos hv hv)
  omega


theorem intersection_obstruction {N v : Nat} (hN : 0 < N) (hv : 0 < v)
    (A : Fin N → Inc l b) (bin : ∀ r i x, A r i x ≤ 1)
    (cap : ∀ r x, 125*d (A r) x ≤ 2*v) (degree : 25*l ≤ 26*v)
    (tri : Nat)
    (count : 1000*S N (fun r => S l (fun i => S l fun j =>
        meet (A r) i j * (meet (A r) i j - 1))) ≤ 2000*tri + N*(v*v))
    (lower : 70*(N*(v*v))+100*tri ≤ 100*S N (fun r => U (A r))) :
    False := by
  apply obstruction hN hv A bin cap degree tri _ lower
  rw [eqS fun r => count_identity (A r) (bin r)]
  exact count

#print axioms count_identity
#print axioms intersection_obstruction
#print axioms moment
#print axioms obstruction
end Neighborhood
