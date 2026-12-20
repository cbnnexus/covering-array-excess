import LightNeighborhood

/-!
A direct light-block bound. All rows are indexed. Matrices use one column
per block (column-symbol pair). No order or uniqueness of row words is assumed.
See Proof.md for the precise correspondence to the written proof.
-/
open Neighborhood
namespace Light
set_option maxHeartbeats 1200000

variable {N b n v : Nat}
def loss (m : Nat) := m*(m-1)+2-2*m
def err (B : Inc N b) (r s : Fin N) :=
  if r = s then 0 else loss (meet B r s)
def dis (B : Inc N b) (r s : Fin N) := if meet B r s = 0 then 1 else 0
def app (B : Inc N b) (D : Inc b b) (r : Fin N) (y : Fin b) :=
  S b fun x => B r x * D x y
def slice (B : Inc N b) (q : Fin n → Fin N) : Inc n b := fun i => B (q i)
def bill (B L : Inc N b) (D : Inc b b) (r : Fin N) (q : Fin n → Fin N) :=
  S b fun y => d (slice L q) y * app B D r y

theorem losses (m : Nat) :
    m*(m-1)+2 = 2*m+loss m ∧ m ≤ 2+loss m := by
  unfold loss
  cases m with
  | zero => decide
  | succ m =>
    simp only [Nat.add_sub_cancel,Nat.succ_mul,Nat.zero_mul]
    have : m ≤ m*m := by
      cases m with
      | zero => exact Nat.le_refl _
      | succ n => rw [Nat.mul_succ]; exact Nat.le_add_left _ _
    have h : 2*m ≤ m*m+1 := by
      have hu := twice m 1
      simpa using hu
    simp only [Nat.zero_add]
    constructor <;> omega

theorem symmetric (B : Inc N b) (r s : Fin N) : meet B r s = meet B s r :=
  eqS fun _ => Nat.mul_comm _ _

theorem sublist (q : Fin n → Fin N) (inj : ∀ i j, q i = q j → i = j)
    (f : Fin N → Nat) : S n (fun i => f (q i)) ≤ S N f := by
  have h : ∀ s, S n (fun i => if q i = s then f s else 0) ≤ f s := by
    intro s
    apply single
    · intro i; split <;> omega
    · intro i j hi hj
      split at hi <;> split at hj <;> first | contradiction | exact inj i j (by omega)
  have hh := mono h
  rw [swap] at hh
  simpa only [oneIndex] using hh

/-- D is the excess matrix, Base is one across columns, zero within a column.
    The hypotheses express the column Gram matrix and k-1 = v+1. -/
theorem gram (B : Inc N b) (Base D : Inc b b)
    (cells : ∀ x y, pairs B x y = (if y = x then v else 0) + Base x y + D x y)
    (cross : ∀ r y, app B Base r y = v+1) (r : Fin N) (y : Fin b) :
    S N (fun s => meet B r s * B s y) = v * B r y + (v+1) + app B D r y := by
  have h : S N (fun s => meet B r s * B s y) = S b (fun x => B r x * pairs B x y) := by
    unfold meet pairs
    simp only [← right,Nat.mul_assoc]
    rw [swap]
    simp only [left]
  rw [h]
  have diag : S b (fun x => B r x * (if y=x then v else 0)) = v * B r y := by
    conv => rhs; rw [← oneIndex y (fun x => v * B r x)]
    apply eqS
    intro x
    by_cases hx : y=x <;> simp [hx,Nat.mul_comm]
  simp only [cells,Nat.mul_add,plus,diag]
  rw [← cross r y]
  rfl

theorem charge (B D0 : Inc N b) (D : Inc b b) (r : Fin N) (q : Fin n → Fin N)
    (inj : ∀ i j, q i = q j → i = j)
    (edge : ∀ i, meet B r (q i) = 2)
    (self : meet B r r = v+2)
    (size : ∀ y, v ≤ d B y)
    (g : ∀ y, S N (fun s => meet B r s * B s y) =
       v * B r y + (v+1) + app B D r y)
    (mask : ∀ i y, D0 i y ≤ B i y) (y : Fin b) :
    d (slice D0 q) y ≤ 1+app B D r y+S N (fun s => dis B r s * B s y) := by
  let t := fun s => meet B r s + dis B r s - 1 - (if r=s then v else 0)
  have he : ∀ s, 1 + (if r=s then v else 0) + t s = meet B r s + dis B r s := by
    intro s
    dsimp only [t,dis]
    by_cases hh : r=s
    · subst s; simp [self]; omega
    · simp only [if_neg hh]; split <;> omega
  have sub := sublist q inj (fun s => t s * B s y)
  have hd : d (slice D0 q) y ≤ S N (fun s => t s * B s y) := by
    apply Nat.le_trans _ sub
    apply mono
    intro i
    have hi := he (q i)
    rw [edge] at hi
    have ht : 1 ≤ t (q i) := by
      by_cases h : r=q i
      · have hz := edge i
        rw [← h,self] at hz
        rw [if_pos h] at hi
        omega
      · rw [if_neg h] at hi; omega
    exact Nat.le_trans (mask _ _) (by simpa using Nat.mul_le_mul_right (B (q i) y) ht)
  have id : ∀ s, B s y + (if r=s then v * B s y else 0) + t s * B s y =
      meet B r s * B s y + dis B r s * B s y := by
    intro s
    have a := congrArg (fun z => z * B s y) (he s)
    simp only [Nat.add_mul,Nat.one_mul] at a
    by_cases hs : r=s <;> simpa only [hs,ite_true,ite_false,Nat.zero_mul] using a
  have total := eqS id
  simp only [plus,oneIndex,g] at total
  have sy : v ≤ S N (fun s => B s y) := size y
  omega

theorem mass (A : Inc n b) : U A = S n (fun i => S n fun j => meet A i j) := by
  unfold U d meet
  simp only [productSum]
  rw [swap b n]
  apply eqS
  intro i
  rw [swap]

/-- Bound all light agreements in the neighborhood, including the diagonal on
    both sides. The neighbor i is counted once in every light block it owns. -/
theorem lights (B L : Inc N b) (D : Inc b b) (r : Fin N) (q : Fin n → Fin N)
    (binary : ∀ i y, B i y ≤ 1) (mask : ∀ i y, L i y ≤ B i y)
    (edge : ∀ i, meet B r (q i) = 2)
    (pay : ∀ y, d (slice L q) y ≤ 1+app B D r y+S N (fun s => dis B r s * B s y))
    (i : Fin n) :
    S n (fun j => meet L (q i) (q j)) ≤
    meet L (q i) (q i) + S b (fun y => L (q i) y * app B D r y) +
      (2*S N (dis B r)+S N (err B (q i))) := by
  have term := mono fun y => Nat.mul_le_mul_left (L (q i) y) (pay y)
  have id : ∀ y, L (q i) y * L (q i) y = L (q i) y := by
    intro y
    have hl := Nat.le_trans (mask (q i) y) (binary (q i) y)
    rcases (show L (q i) y = 0 ∨ L (q i) y = 1 by omega) with h|h <;> simp [h]
  have lim : S b (fun y => L (q i) y * S N (fun s => dis B r s * B s y)) ≤
      2*S N (dis B r)+S N (err B (q i)) := by
    simp only [← left]
    rw [swap,← plus]
    apply mono
    intro s
    have hb : S b (fun y => L (q i) y * (dis B r s * B s y)) ≤
        dis B r s * meet B (q i) s := by
      unfold meet
      rw [← left]
      apply mono
      intro y
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (mask _ _))
    apply Nat.le_trans hb
    by_cases hh : meet B r s = 0
    · have hn : q i ≠ s := fun e => by rw [← e,edge i] at hh; contradiction
      simp only [err,if_neg hn,dis,if_pos hh,Nat.one_mul,Nat.mul_one]
      exact (losses _).2
    · simp [dis,hh]
  unfold meet
  rw [swap n b]
  simp only [left,id]
  simp only [d,slice,Nat.mul_add,Nat.mul_one,plus] at term
  exact Nat.le_trans term (Nat.add_le_add_left lim _)

theorem point {j l m : Nat} (split : j+l=m) :
    j*(j-1)+2 ≤ 2*j+2*l+loss m := by
  have h : j ≤ m := by omega
  have h1 := Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
  have h2 := (losses m).1
  omega

theorem local_count (B H L : Inc N b) (D : Inc b b) (r : Fin N) (q : Fin n → Fin N)
    (inj : ∀ i j, q i = q j → i = j)
    (binary : ∀ i y, B i y ≤ 1) (mask : ∀ i y, L i y ≤ B i y)
    (binH : ∀ i y, H i y ≤ 1)
    (split : ∀ i j, meet H i j+meet L i j=meet B i j)
    (edge : ∀ i, meet B r (q i) = 2)
    (pay : ∀ y, d (slice L q) y ≤ 1+app B D r y+S N (fun s => dis B r s * B s y))
    (small : ∀ i, 1000*(meet H (q i) (q i)*meet H (q i) (q i)+2) ≤ 5*v)
    (zeros : 2000*S N (dis B r) ≤ 31*v)
    (slack : ∀ i, 1000*S N (err B (q i)) ≤ 31*v) :
    1000*C (slice H q)+2000*(n*n) ≤
      2000*U (slice H q)+2000*bill B L D r q+160*(n*v) := by
  let a := fun i j => meet H (q i) (q j)
  let f := fun i => S b (fun y => L (q i) y * app B D r y)
  have hrow : ∀ i, 1000*S n (fun j => a i j * (a i j-1))+2000*n ≤
      2000*S n (a i)+2000*f i+160*v := by
    intro i
    have t : ∀ j, a i j*(a i j-1)+2+(if i=j then 2*meet L (q i) (q j) else 0) ≤
        2*a i j+2*meet L (q i) (q j)+err B (q i) (q j)+
        (if i=j then a i j*a i j+2 else 0) := by
      intro j
      by_cases hij : i=j
      · subst j
        simp only [ite_true]
        have := Nat.mul_le_mul_left (a i i) (Nat.sub_le (a i i) 1)
        omega
      · have ne : q i ≠ q j := fun h => hij (inj i j h)
        simp only [err,if_neg hij,if_neg ne,Nat.add_zero]
        exact point (split _ _)
    have ht := mono t
    simp only [plus,const,oneIndex,left] at ht
    have sub := sublist q inj (err B (q i))
    have l := lights B L D r q binary mask edge pay i
    have s := slack i
    have m : 1000*(a i i*a i i+2) ≤ 5*v := small i
    change _ ≤ 2000*S n (fun j => a i j) + _ + _
    dsimp only [f]
    omega
  have total := mono hrow
  simp only [plus,left,const,Nat.mul_left_comm n] at total
  have he : bill B L D r q = S n f := by
    unfold bill d
    simp only [← right]
    rw [swap]
    rfl
  rw [he,count_identity (slice H q) (fun i => binH (q i)),mass]
  exact total

/-- The row-density obstruction for a single regular center r, using only
    its own neighbors, the slack caps, and the projection identities. -/
theorem density (hv : 0 < v) (B H L : Inc N b) (Base D : Inc b b)
    (r : Fin N) (q : Fin n → Fin N)
    (inj : ∀ i j, q i = q j → i = j)
    (binary : ∀ i y, B i y ≤ 1)
    (mL : ∀ i y, L i y ≤ B i y) (mH : ∀ i y, H i y ≤ B i y)
    (split : ∀ i j, meet H i j+meet L i j=meet B i j)
    (cells : ∀ x y, pairs B x y = (if y = x then v else 0) + Base x y + D x y)
    (cross : ∀ i y, app B Base i y = v+1)
    (self : meet B r r = v+2)
    (size : ∀ y, v ≤ d B y)
    (edge : ∀ i, meet B r (q i) = 2)
    (degree : 25*n ≤ 26*v)
    (small : ∀ i, 1000*(meet H (q i) (q i)*meet H (q i) (q i)+2) ≤ 5*v)
    (zeros : 2000*S N (dis B r) ≤ 31*v)
    (slack : ∀ i, 1000*S N (err B (q i)) ≤ 31*v)
    (cost : ∀ y, 2000*(1+app B D r y) ≤ v) :
    10*(n*v) ≤ 9*(v*v)+10*bill B L D r q := by
  have g := gram B Base D cells cross r
  have paid := charge B L D r q inj edge self size g mL
  have binH := fun i y => Nat.le_trans (mH i y) (binary i y)
  have cap : ∀ y, 125*d (slice H q) y ≤ 2*v := by
    intro y
    have h := charge B H D r q inj edge self size g mH y
    have hh : S N (fun s => dis B r s * B s y) ≤ S N (dis B r) := by
      apply mono
      intro s
      simpa using Nat.mul_le_mul_left (dis B r s) (binary s y)
    have := cost y
    omega
  have lc := local_count B H L D r q inj binary mL binH split edge paid small zeros slack
  have rb := row_bound hv (slice H q) (fun i => binH (q i)) cap degree
  have sq := twice n v
  rw [Nat.mul_assoc] at sq
  have := Nat.zero_le (v*v)
  have := Nat.zero_le (n*v)
  omega

#print axioms density
end Light
