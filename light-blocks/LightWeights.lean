import LightRows

/-! Integer weights and the cut. Explicit sums over ordered pairs of blocks.
    mu is zero on the diagonal. A cell of size 1+d has weight min(T,d)
    at each occurrence. All inequalities below are finite. -/
open Neighborhood
namespace Light
set_option maxHeartbeats 1500000
variable {N b v : Nat}

def sum2 (f : Inc b b) := S b fun x => S b (f x)
theorem plus2 (f g : Inc b b) :
    sum2 (fun x y => f x y+g x y) = sum2 f+sum2 g := by
  simp only [sum2,plus]
theorem left2 (c : Nat) (f : Inc b b) :
    sum2 (fun x y => c*f x y) = c*sum2 f := by simp only [sum2,left]
theorem mono2 {f g : Inc b b} (h : ∀ x y, f x y ≤ g x y) : sum2 f ≤ sum2 g :=
  mono fun x => mono (h x)
theorem eq2 {f g : Inc b b} (h : ∀ x y, f x y = g x y) : sum2 f = sum2 g :=
  eqS fun x => eqS (h x)

namespace Cover
variable (A : Cover N b v)
def mu (r : Fin N) (x y : Fin b) := if x=y then 0 else A.B r x*A.B r y
def cell (x y : Fin b) := S N fun r => A.mu r x y
def delta (x y : Fin b) := A.cell x y-1
def price (T : Nat) (x y : Fin b) := min T (A.delta x y)
def pay (r : Fin N) (f : Inc b b) := sum2 fun x y => A.mu r x y * f x y
def R (r : Fin N) := A.pay r A.delta
def P (T : Nat) (r : Fin N) := A.pay r (A.price T)
def sqD (r : Fin N) := A.pay r (fun x y => A.delta x y*A.delta x y)

theorem mu_bin (r : Fin N) (x y : Fin b) : A.mu r x y ≤ 1 := by
  unfold mu
  split
  · decide
  · exact Nat.mul_le_mul (A.bin r x) (A.bin r y)

theorem delta_le (x y : Fin b) : A.delta x y ≤ A.D x y := by
  by_cases hh : x=y
  · simp [delta,cell,mu,hh,const]
  · have hn : y ≠ x := Ne.symm hh
    have h : A.cell x y = pairs A.B x y := by simp [cell,mu,hh,pairs]
    rw [delta,h,A.cells,if_neg hn]
    unfold base
    split <;> omega

theorem price_sum {E : Nat} (he : N=v*v+E) (T : Nat) :
    S N (A.P T) ≤ (T+1)*((v+2)*((v+2)*E)) := by
  have hh : S N (A.P T) = sum2 (fun x y => A.cell x y * A.price T x y) := by
    unfold P pay sum2 cell
    rw [swap]
    apply eqS
    intro x
    rw [swap]
    simp only [right]
  rw [hh,← A.totalD he,swap b b (fun y x => A.D x y)]
  change _ ≤ (T+1)*sum2 A.D
  rw [← left2]
  apply mono2
  intro x y
  have h := A.delta_le x y
  have hl : A.price T x y ≤ T := Nat.min_le_left _ _
  have hd : A.price T x y ≤ A.delta x y := Nat.min_le_right _ _
  have ha : A.cell x y ≤ A.delta x y+1 := by unfold delta; omega
  have h1 := Nat.mul_le_mul ha (Nat.le_refl (A.price T x y))
  have h2 := Nat.mul_le_mul hl h
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (A.delta x y)] at h1
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem h_sum {E : Nat} (he : N=v*v+E) :
    S N A.h ≤ (v+E)*((v+2)*E) := by
  have ub : ∀ x, A.e x ≤ E := by
    intro x
    have id : S b (fun y => if A.group y=A.group x then d A.B y else 0) = N := by
      have per : ∀ y, (if A.group y=A.group x then d A.B y else 0) =
          S N (fun r => if A.group y=A.group x then A.B r y else 0) := by
        intro y
        by_cases hh : A.group y=A.group x <;> simp [hh,d,const]
      rw [eqS per,swap]
      simp only [A.word,const,Nat.mul_one]
    have t : ∀ y, (if A.group y=A.group x then 1 else 0)*v+
          (if x=y then A.e y else 0) ≤ (if A.group y=A.group x then d A.B y else 0) := by
      intro y
      rw [A.size_e]
      by_cases hh : x=y
      · subst y; simp
      · rw [if_neg hh]
        split <;> simp <;> omega
    have ht := mono t
    rw [plus,right,A.alphabet,oneIndex,id] at ht
    omega
  unfold h
  rw [swap,← A.totalE he,← left]
  apply mono
  intro x
  rw [right]
  change d A.B x*A.e x ≤ _
  rw [A.size_e]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (ub x) _)

theorem sq_bound (r : Fin N) : A.sqD r ≤ A.h r*A.h r := by
  unfold h
  rw [productSum]
  apply mono2
  intro x y
  have dx := Nat.le_trans (A.delta_le x y) (A.Dmin x y)
  have dy := A.delta_le x y
  rw [A.Dsym] at dy
  have h := Nat.mul_le_mul dx (Nat.le_trans dy (A.Dmin y x))
  simp only [mu]
  split
  · simp
  · rw [Nat.mul_mul_mul_comm (A.B r x) (A.e x)]
    exact Nat.mul_le_mul_left _ h

def ff (r s : Fin N) := meet A.B r s * (meet A.B r s-1)

theorem common (r s : Fin N) :
    A.ff r s = sum2 (fun x y => A.mu r x y * A.mu s x y) := by
  have h := rowPairs (fun x => A.B r x * A.B s x)
    (fun x => Nat.mul_le_mul (A.bin r x) (A.bin s x))
  unfold ff meet
  rw [← h]
  apply eq2
  intro x y
  by_cases h : x=y
  · simp [mu,h]
  · simp only [mu,if_neg h]
    ac_rfl

theorem sum_ff (r : Fin N) : S N (A.ff r) = A.R r+A.ff r r := by
  have ht : S N (A.ff r) = A.pay r (A.cell) := by
    rw [eqS (A.common r)]
    unfold pay sum2 cell
    rw [swap]
    apply eqS
    intro x
    rw [swap]
    simp only [left]
  rw [ht,A.common r]
  unfold R pay
  rw [← plus2]
  apply eq2
  intro x y
  have h := A.mu_bin r x y
  have hc : A.mu r x y ≤ A.cell x y := term_le (fun s => A.mu s x y) r
  rcases (show A.mu r x y=0 ∨ A.mu r x y=1 by omega) with h0|h0
  · simp [h0]
  · simp only [h0,Nat.one_mul,delta]
    omega

theorem slack_eq {E : Nat} (he : N=v*v+E) (r : Fin N) :
    S N (err A.B r)+2*v+2*A.h r = A.R r+2*(1+E) := by
  have t : ∀ s, A.ff r s+2+(if r=s then 2*meet A.B r s else 0) =
       2*meet A.B r s + err A.B r s + (if r=s then A.ff r s+2 else 0) := by
    intro s
    by_cases h : r=s
    · subst s; simp [err]; omega
    · simp only [if_neg h,err,Nat.add_zero,ff]
      exact (losses _).1
  have ht := eqS t
  rw [plus,plus,oneIndex,plus,plus,oneIndex,A.sum_ff,const,left,A.row_agree,Nat.add_mul] at ht
  rw [A.self,show S N (fun i => err A.B r i) = S N (err A.B r) by rfl] at ht
  omega

/-- Split cells at T. Above T, the full T pays for a Young inequality. -/
theorem trunc (d T q h : Nat) :
    2*h*q*T*d ≤ 2*h*q*T*min T d + (h*h)*min T d + (q*q*T)*(d*d) := by
  by_cases hd : d ≤ T
  · rw [Nat.min_eq_right hd]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  · rw [Nat.min_eq_left (by omega)]
    have t := Nat.mul_le_mul_right T (twice h (q*d))
    rw [Nat.add_mul] at t
    apply Nat.le_trans _ (Nat.add_le_add_right (Nat.le_add_left _ _) _)
    rw [show 2*h*q*T*d=2*h*(q*d)*T by ac_rfl,
        show q*q*T*(d*d)=q*d*(q*d)*T by ac_rfl]
    exact t

theorem dual_price (T q : Nat) (r : Fin N) :
    2*q*T*A.R r ≤ 2*q*T*A.P T r + A.h r*(A.P T r+T*(q*q)) := by
  have term : ∀ x y, (2*A.h r*q*T)*(A.mu r x y*A.delta x y) ≤
      (2*A.h r*q*T)*(A.mu r x y*A.price T x y) +
      (A.h r*A.h r)*(A.mu r x y*A.price T x y) +
      (q*q*T)*(A.mu r x y*(A.delta x y*A.delta x y)) := by
    intro x y
    simp only [Nat.mul_left_comm _ (A.mu r x y),← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (trunc _ _ _ _)
  have t := mono2 term
  simp only [plus2,left2] at t
  change (2*A.h r*q*T)*A.R r ≤ (2*A.h r*q*T)*A.P T r+
      A.h r*A.h r*A.P T r+q*q*T*A.sqD r at t
  have hb := A.sq_bound r
  by_cases hh : A.h r=0
  · have hz : A.R r ≤ A.sqD r := by
      apply mono2
      intro x y
      apply Nat.mul_le_mul_left
      change A.delta x y ≤ A.delta x y*A.delta x y
      cases A.delta x y with
      | zero => exact Nat.zero_le _
      | succ d => rw [Nat.mul_succ]; exact Nat.le_add_left _ _
    rw [hh,Nat.zero_mul] at hb
    rw [show A.R r=0 by omega]
    simp
  · apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hh)
    have ht := Nat.le_trans t (Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _)
    simp only [Nat.mul_add]
    rw [← Nat.add_assoc]
    simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] at ht ⊢
    exact ht

variable (G : Fin N → Bool)
def part (x y : Fin b) := S N fun r => if G r then A.mu r x y else 0
def piece (f : Inc b b) := S N fun r => if G r then A.pay r f else 0

theorem piece_eq (f : Inc b b) :
    A.piece G f = sum2 (fun x y => A.part G x y * f x y) := by
  have t : ∀ r, (if G r then A.pay r f else 0) =
      sum2 (fun x y => (if G r then A.mu r x y else 0)*f x y) := by
    intro r
    cases h : G r <;> simp [pay,sum2,h,const]
  unfold piece
  rw [eqS t]
  unfold sum2 part
  rw [swap]
  apply eqS
  intro x
  rw [swap]
  simp only [right]

theorem part_sum (x y : Fin b) :
    A.part G x y+A.part (fun r => !(G r)) x y = A.cell x y := by
  unfold part cell
  rw [← plus]
  apply eqS
  intro r
  cases h : G r <;> simp [h]

theorem cut_eq :
    A.cut G = sum2 (fun x y => A.part G x y*A.part (fun r => !(G r)) x y) := by
  have row : ∀ r, A.cutRow G r = A.pay r (A.part (fun s => !(G s))) := by
    intro r
    have t : ∀ s, (if G s then 0 else A.ff r s) =
        sum2 (fun x y => A.mu r x y * (if !(G s) then A.mu s x y else 0)) := by
      intro s
      cases h : G s <;> simp [h,A.common,sum2,const]
    change S N (fun s => if G s then 0 else A.ff r s) = _
    rw [eqS t]
    unfold sum2 pay part
    rw [swap]
    apply eqS
    intro x
    rw [swap]
    simp only [left]
  rw [← A.piece_eq G (A.part (fun r => !(G r)))]
  unfold cut piece
  simp only [row]

theorem charge_cut (g f T u d : Nat) (hc : d=g+f-1) :
    (2*u*T)*(g*f) ≤ T*(g*(d*d)) + (u*u)*(f*min T d) + (2*u*T)*(g*min T d) := by
  by_cases hg : g=0
  · simp [hg]
  by_cases hf : f=0
  · simp [hf]
  have h1 : f≤d := by omega
  have h2 : g≤d := by omega
  by_cases hd : d≤T
  · rw [Nat.min_eq_right hd]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)) (Nat.le_add_left _ _)
  · rw [Nat.min_eq_left (by omega)]
    -- Use g f ≤ d² to pay for the quadratic term.
    have hh := Nat.mul_le_mul_left (g*T) (Nat.mul_le_mul h2 h1)
    have t := Nat.mul_le_mul_left (f*T) (twice g u)
    rw [Nat.mul_add] at t
    rw [show f*T*(g*g)=g*T*(g*f) by ac_rfl,
        show f*T*(2*g*u)=2*u*T*(g*f) by ac_rfl,
        show f*T*(u*u)=u*u*(f*T) by ac_rfl] at t
    rw [show g*T*(d*d)=T*(g*(d*d)) by ac_rfl] at hh
    exact Nat.le_trans t (Nat.le_trans (Nat.add_le_add_right hh _) (Nat.le_add_right _ _))

theorem cut_bound (T u : Nat) :
    (2*u*T)*A.cut G ≤ T*(S N fun r => if G r then A.sqD r else 0) +
      (u*u)*(S N fun r => if G r then 0 else A.P T r) +
      (2*u*T)*(S N fun r => if G r then A.P T r else 0) := by
  have h : ∀ r, (if G r then 0 else A.P T r) =
      (if !(G r) then A.pay r (A.price T) else 0) := by
    intro r; cases h : G r <;> simp [P,h]
  rw [eqS h,A.cut_eq]
  change _ ≤ T*A.piece G (fun x y => A.delta x y*A.delta x y) +
    (u*u)*A.piece (fun r => !(G r)) (A.price T) + (2*u*T)*A.piece G (A.price T)
  simp only [piece_eq,← left2,← plus2]
  apply mono2
  intro x y
  exact charge_cut _ _ _ _ _ (by rw [A.part_sum,delta])

end Cover
end Light
