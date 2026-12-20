import LightLocal

/-! Center one incidence factor using an integer square. The only norm needed
    is the row sum of positive excess agreement, on regular rows only. -/
open Neighborhood
namespace Light
set_option maxHeartbeats 1600000
variable {N b v k n : Nat}
def pos (B : Inc N b) (i j : Fin N) := meet B i j - 1
def col (B : Inc N b) (w : Fin N → Nat) (x : Fin b) :=
  S N fun i => B i x * w i
def sq {a : Nat} (w : Fin a → Nat) := S a fun i => w i * w i

theorem col_total (B : Inc N b) (w : Fin N → Nat)
    (width : ∀ i, S b (B i) = k) : S b (col B w) = k*S N w := by
  unfold col
  rw [swap]
  simp only [right,width,left]

theorem gram_sq (B : Inc N b) (w : Fin N → Nat) :
    sq (col B w) = S N (fun i => S N fun j => meet B i j * (w i * w j)) := by
  unfold sq col
  simp only [productSum]
  rw [swap]
  apply eqS
  intro i
  rw [swap]
  apply eqS
  intro j
  unfold meet
  rw [← right]
  apply eqS
  intro x
  ac_rfl

theorem gram_bound (B : Inc N b) (w : Fin N → Nat)
    (reg : ∀ i, w i ≠ 0 → S N (pos B i) ≤ 3*v) :
    sq (col B w) ≤ S N w*S N w + 3*v*sq w := by
  have term : ∀ i j, 2*(meet B i j * (w i*w j)) ≤
      2*(w i*w j) + (w i*w i)*pos B i j + (w j*w j)*pos B j i := by
    intro i j
    have h : meet B i j ≤ 1 + pos B i j := by unfold pos; omega
    have h1 := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (w i*w j) h)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add] at h1
    have h2 := Nat.mul_le_mul_right (pos B i j) (twice (w i) (w j))
    rw [Nat.add_mul,Nat.mul_assoc 2, Nat.mul_assoc 2,Nat.mul_comm _ (pos B i j)] at h2
    have sym : pos B j i = pos B i j := by unfold pos; rw [symmetric B j i]
    rw [sym,Nat.add_assoc]
    exact Nat.le_trans h1 (Nat.add_le_add_left h2 _)
  have lim : S N (fun i => S N fun j => w i*w i*pos B i j) ≤ 3*v*sq w := by
    unfold sq
    rw [← left]
    apply mono
    intro i
    rw [left,Nat.mul_comm (3*v)]
    by_cases h : w i = 0
    · simp [h]
    · exact Nat.mul_le_mul_left _ (reg i h)
  have t := mono fun i => mono (term i)
  simp only [plus] at t
  rw [swap N N (fun i j => w j*w j*pos B j i)] at t
  simp only [left  N 2,← productSum] at t
  rw [gram_sq]
  have he : S N (fun i => w i) = S N w := rfl
  rw [he] at t
  omega

theorem local_sq (B L : Inc N b) (q : Fin n → Fin N)
    (inj : ∀ i j, q i = q j → i = j) (mask : ∀ i y, L i y ≤ B i y)
    (deg : 25*n ≤ 26*v)
    (reg : ∀ i, S N (pos B (q i)) ≤ 3*v) :
    sq (d (slice L q)) ≤ 5*(v*v) := by
  change U (slice L q) ≤ _
  rw [mass]
  have row : ∀ i, S n (fun j => meet (slice L q) i j) ≤ n+3*v := by
    intro i
    have h : ∀ j, meet (slice L q) i j ≤ 1+pos B (q i) (q j) := by
      intro j
      have h0 : meet (slice L q) i j ≤ meet B (q i) (q j) :=
        mono fun x => Nat.mul_le_mul (mask _ x) (mask _ x)
      unfold pos
      omega
    have hh := mono h
    rw [plus,const,Nat.mul_one] at hh
    have := Nat.le_trans (sublist q inj (pos B (q i))) (reg i)
    omega
  have t := mono row
  rw [const] at t
  apply Nat.le_trans t
  have h := Nat.mul_le_mul deg (show 25*(n+3*v) ≤ 101*v by omega)
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 26] at h
  have := Nat.zero_le (v*v)
  omega

/-- Young inequality with the mean subtracted, multiplied by v². -/
theorem young (v c e s : Nat) :
    2000*(v*(v*v))*(e*c) + (2*v)*c*s ≤
    (v*v)*(c*c) + (1000000*(v*(v*(v*v))))*(e*e) + s*s + (2000*(v*v))*e*s := by
  let x := v*c
  let y := 1000*v*v*e
  have h := twice x (y+s)
  rw [Nat.mul_add,Nat.add_mul,Nat.mul_add y,Nat.mul_add s,Nat.mul_comm s y] at h
  have eq : y*s+y*s = (2000*(v*v))*e*s := by
    rw [← Nat.two_mul,show 2000=2*1000 by rfl]
    dsimp only [y]
    ac_rfl
  have he : 2*x*y = 2000*(v*(v*v))*(e*c) := by
    rw [show 2000=2*1000 by rfl]
    dsimp only [x,y]
    ac_rfl
  have hf : 2*x*s = (2*v)*c*s := by dsimp only [x]; ac_rfl
  have hg : x*x = v*v*(c*c) := by dsimp only [x]; ac_rfl
  have hj : y*y = (1000000*(v*(v*(v*v))))*(e*e) := by
    rw [show 1000000=1000*1000 by rfl]
    dsimp only [y]
    ac_rfl
  rw [he,hf,hg,hj] at h
  omega

theorem dual_bound (hv : 0 < v) (hk : v ≤ k) (hb : b=k*v)
    (c e : Fin b → Nat) (s u : Nat)
    (tot : S b c = k*s) (var : sq c ≤ s*s + 3*v*u) :
    2000*v*(S b (fun x => e x*c x)) ≤
      3*v*u+1000000*(v*v)*sq e+2000*(S b e)*s := by
  have t := mono fun x => young v (c x) (e x) s
  simp only [plus,right,left,const] at t
  have hc := Nat.mul_le_mul_left (v*v) var
  rw [Nat.mul_add] at hc
  have hk' := Nat.mul_le_mul_right (s*s) (Nat.mul_le_mul_left v hk)
  have hcross : (2*v)*(k*s)*s = 2*(v*k*(s*s)) := by ac_rfl
  have hb' : b*s*s = v*k*(s*s) := by rw [hb,Nat.mul_comm k,Nat.mul_assoc (v*k)]
  rw [show S b (fun i => c i) = k*s from tot,hcross,hb'] at t
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hv hv)
  rw [Nat.mul_add,Nat.mul_add,
      show v*v*(2000*v*S b (fun x => e x*c x)) =
        2000*(v*(v*v))*S b (fun x => e x*c x) by ac_rfl,
      show v*v*(1000000*(v*v)*sq e) = (1000000*(v*(v*(v*v))))*sq e by ac_rfl,
      show v*v*(2000*(S b e)*s) = (2000*(v*v))*S b e*s by ac_rfl]
  unfold sq at *
  rw [show S b (fun i => e i) = S b e by rfl] at t
  omega

variable (B L : Inc N b) (D : Inc b b)
variable (deg : Fin N → Nat) (q : (r : Fin N) → Fin (deg r) → Fin N)

def loadY (y : Fin b) (r : Fin N) := d (slice L (q r)) y
def totalBill := S N (fun r => bill B L D r (q r))

theorem expand_bill :
    totalBill B L D deg q = S b (fun y => S b fun x => D x y * col B (loadY L deg q y) x) := by
  unfold totalBill bill
  rw [swap]
  apply eqS
  intro y
  unfold app col loadY
  simp only [← left]
  rw [swap]
  apply eqS
  intro x
  apply eqS
  intro i
  ac_rfl

theorem load_sq (inj : ∀ r i j, q r i = q r j → i = j) (mask : ∀ i y, L i y ≤ B i y)
    (degree : ∀ r, 25*deg r ≤ 26*v)
    (reg : ∀ r i, S N (pos B (q r i)) ≤ 3*v) :
    S b (fun y => sq (loadY L deg q y)) ≤ 5*(N*(v*v)) := by
  unfold sq loadY
  rw [swap]
  have h := mono fun r => local_sq B L (q r) (inj r) mask (degree r) (reg r)
  rw [const,Nat.mul_left_comm] at h
  exact h

def dsq := S b (fun y => sq (fun x => D x y))
def means := S b (fun y => (S b (fun x => D x y)) * S N (loadY L deg q y))

theorem light_bound (hv : 0 < v) (hk : v ≤ k) (hb : b=k*v)
    (width : ∀ r, S b (B r) = k)
    (reg : ∀ r, deg r ≠ 0 → S N (pos B r) ≤ 3*v)
    (hload : S b (fun y => sq (loadY L deg q y)) ≤ 5*(N*(v*v)))
    (hd : 1000000*v*dsq D ≤ 3*(N*(v*v)))
    (hm : 1000*means L D deg q ≤ v*(N*(v*v))) :
    100*totalBill B L D deg q ≤ N*(v*v) := by
  have per : ∀ y, 2000*v*(S b (fun x => D x y*col B (loadY L deg q y) x)) ≤
      3*v*sq (loadY L deg q y)+1000000*(v*v)*sq (fun x => D x y)+
      2000*(S b fun x => D x y)*S N (loadY L deg q y) := by
    intro y
    apply dual_bound hv hk hb _ _ _ _ (col_total B _ width)
    apply gram_bound
    intro r hr
    apply reg r
    intro hz
    apply hr
    unfold loadY d slice
    have empty : ∀ a, a=0 → ∀ f, S a f = 0 := by
      intro a h f
      subst a
      rfl
    exact empty _ hz _
  have t := mono per
  rw [expand_bill]
  simp only [plus,left,Nat.mul_assoc 2000] at t
  have h1 := Nat.mul_le_mul_left (3*v) hload
  have h2 := Nat.mul_le_mul_left v hd
  rw [show 3*v*(5*(N*(v*v))) = 15*(v*(N*(v*v))) by rw [show 15=3*5 by rfl]; ac_rfl] at h1
  rw [show v*(1000000*v*dsq D) = 1000000*(v*v)*dsq D by ac_rfl,Nat.mul_left_comm v 3] at h2
  unfold dsq at h2
  unfold means at hm
  apply Nat.le_of_mul_le_mul_left _ hv
  rw [Nat.mul_left_comm v 100]
  omega

/-- Replace D by its light columns in the total bill. The omitted columns
    of L are zero, irrespective of which rows occur in each neighborhood. -/
theorem same_bill (D0 : Inc b b)
    (keep : ∀ y, (∀ i, L i y=0) ∨ (∀ x, D0 x y = D x y)) :
    totalBill B L D deg q = totalBill B L D0 deg q := by
  apply eqS
  intro r
  apply eqS
  intro y
  rcases keep y with h|h
  · simp only [d,slice,h,const,Nat.mul_zero,Nat.zero_mul]
  · simp only [app,h]

/-- Joint finite obstruction. In irregular rows use degree zero. Each list
    q r contains distinct indices, and even across lists the row words may
    repeat. No transitivity or distinctness assumption is required. -/
theorem degree_obstruction (hv : 0 < v) (hN : 0 < N) (hk : v ≤ k) (hb : b=k*v)
    (H : Inc N b) (Base D0 : Inc b b)
    (width : ∀ r, S b (B r) = k)
    (inj : ∀ r i j, q r i = q r j → i = j)
    (binary : ∀ i y, B i y ≤ 1)
    (mL : ∀ i y, L i y ≤ B i y) (mH : ∀ i y, H i y ≤ B i y)
    (split : ∀ i j, meet H i j+meet L i j=meet B i j)
    (cells : ∀ x y, pairs B x y = (if y = x then v else 0) + Base x y + D x y)
    (cross : ∀ i y, app B Base i y = v+1)
    (self : ∀ r, meet B r r = v+2)
    (size : ∀ y, v ≤ d B y)
    (edge : ∀ r i, meet B r (q r i) = 2)
    (degree : ∀ r, 25*deg r ≤ 26*v)
    (small : ∀ r i, 1000*(meet H (q r i) (q r i)*meet H (q r i) (q r i)+2) ≤ 5*v)
    (zeros : ∀ r, deg r ≠ 0 → 2000*S N (dis B r) ≤ 31*v)
    (slack : ∀ r i, 1000*S N (err B (q r i)) ≤ 31*v)
    (cost : ∀ r, deg r ≠ 0 → ∀ y, 2000*(1+app B D r y) ≤ v)
    (reg : ∀ r, deg r ≠ 0 → S N (pos B r) ≤ 3*v)
    (nbreg : ∀ r i, S N (pos B (q r i)) ≤ 3*v)
    (keep : ∀ y, (∀ i, L i y=0) ∨ (∀ x, D0 x y = D x y))
    (hd : 1000000*v*dsq D0 ≤ 3*(N*(v*v)))
    (hm : 1000*means L D0 deg q ≤ v*(N*(v*v)))
    (many : 920*(N*v) ≤ 1000*S N deg) : False := by
  have hrow : ∀ r, 10*(deg r*v) ≤ 9*(v*v)+10*bill B L D r (q r) := by
    intro r
    by_cases h : deg r = 0
    · rw [show deg r*v=0 by rw [h,Nat.zero_mul]]
      simp
    · exact density hv B H L Base D r (q r) (inj r) binary mL mH split cells cross
        (self r) size (edge r) (degree r) (small r) (zeros r h) (slack r) (cost r h)
  have hh := mono hrow
  rw [left,right,plus,const,left,Nat.mul_left_comm N 9] at hh
  have hl := load_sq B L deg q inj mL degree nbreg
  have ht := light_bound B L D0 deg q hv hk hb width reg hl hd hm
  rw [← same_bill B L D deg q D0 keep] at ht
  unfold totalBill at ht
  have hm' := Nat.mul_le_mul_right v many
  rw [Nat.mul_assoc 920,Nat.mul_assoc N,Nat.mul_assoc 1000] at hm'
  have hpos := Nat.mul_pos hN (Nat.mul_pos hv hv)
  rw [show S N (fun i => deg i) = S N deg by rfl] at hh
  omega

#print axioms degree_obstruction
end Light
