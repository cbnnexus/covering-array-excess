import LightWeights

open Neighborhood
namespace Light
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {v E q N b : Nat}
abbrev T : Nat := 100000000
def weight (h p : Nat) := 200000000*h+p

theorem four (x y : Nat) : 4*(x*y) ≤ (x+y)*(x+y) := by
  have h := twice x y
  rw [Nat.mul_assoc] at h
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm y x]
  omega

theorem envelope {h p R w : Nat}
    (hp : 2*q*T*R ≤ 2*q*T*p+h*(p+T*(q*q)))
    (cap : weight h p ≤ w*(q*q)) :
    160000000000000000*(q*R) ≤
      160000000000000000*(w*(q*(q*q))) + ((w+T)*(w+T))*((q*q)*(q*q)) := by
  have hu := Nat.mul_le_mul_left (8*T) hp
  rw [Nat.mul_add] at hu
  have h1 := four (200000000*h) (p+T*(q*q))
  have h2 : 200000000*h+(p+T*(q*q)) ≤ (w+T)*(q*q) := by
    rw [Nat.add_mul]
    unfold weight at cap
    omega
  have h3 := Nat.le_trans h1 (Nat.mul_le_mul h2 h2)
  rw [Nat.mul_mul_mul_comm (w+T) (q*q) (w+T) (q*q),
      show 4*(200000000*h*(p+T*(q*q))) = 8*T*(h*(p+T*(q*q))) by
        rw [show 200000000=2*T by rfl,show 8=4*2 by rfl]; ac_rfl] at h3
  have s : ∀ x, 8*T*(2*q*T*x)=160000000000000000*(q*x) := by
    intro x
    rw [show 160000000000000000=8*T*2*T by rfl]
    ac_rfl
  rw [s,s] at hu
  have pp : p ≤ w*(q*q) := by unfold weight at cap; omega
  have t := Nat.mul_le_mul_left q pp
  rw [Nat.mul_left_comm q w] at t
  omega

theorem scale (hq : 10000000000000000 ≤ q) (hv : q*(q*q) ≤ 2*v) :
    0 < q*(q*q) ∧ 10000000000000000*(q*(q*q)) ≤ (q*q)*(q*q) ∧
    (q*q)*(q*q) ≤ 2*(q*v) := by
  have hq0 : 0<q := by omega
  have h := Nat.mul_le_mul_right (q*(q*q)) hq
  have hh := Nat.mul_le_mul_left q hv
  rw [← Nat.mul_assoc q q (q*q)] at h hh
  rw [Nat.mul_left_comm q 2] at hh
  exact ⟨Nat.mul_pos hq0 (Nat.mul_pos hq0 hq0),h,hh⟩

theorem row_floor {h p R L : Nat}
    (hq : 10000000000000000 ≤ q) (hv : q*(q*q) ≤ 2*v)
    (he : 1+E ≤ 2*(q*q))
    (sl : L+2*v+2*h=R+2*(1+E))
    (hp : 2*q*T*R ≤ 2*q*T*p+h*(p+T*(q*q))) :
    299999990*(q*q) ≤ weight h p := by
  by_cases cap : weight h p ≤ 299999990*(q*q)
  · have hh := envelope hp cap
    rw [show (299999990+T)*(299999990+T)=159999992000000100 by rfl] at hh
    obtain ⟨h0,h1,_⟩ := scale hq hv
    have h3 := Nat.mul_le_mul_left q (show q*(q*q) ≤ R+4*(q*q) by omega)
    rw [← Nat.mul_assoc q q,Nat.mul_add,Nat.mul_left_comm q 4] at h3
    omega
  · omega

theorem row_slack {h p R L : Nat}
    (hq : 10000000000000000 ≤ q) (hv : q*(q*q) ≤ 2*v)
    (he : 1+E ≤ 2*(q*q))
    (sl : L+2*v+2*h=R+2*(1+E))
    (hp : 2*q*T*R ≤ 2*q*T*p+h*(p+T*(q*q)))
    (cap : weight h p ≤ 302000000*(q*q)) :
    1000*L ≤ 31*v := by
  have hh := envelope hp cap
  rw [show (302000000+T)*(302000000+T)=161604000000000000 by rfl] at hh
  obtain ⟨h0,h1,h2⟩ := scale hq hv
  have h3 := Nat.mul_le_mul_left q (show L+2*v ≤ R+4*(q*q) by omega)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm q 4,Nat.mul_left_comm q 2] at h3
  apply Nat.le_of_mul_le_mul_left _ (show 0<q by omega)
  rw [Nat.mul_left_comm q 1000,Nat.mul_left_comm q 31]
  omega

theorem discard_bound (hq : 10000000000000000 ≤ q)
    (w p : Fin N → Nat) (G : Fin N → Bool)
    (lower : ∀ i, 299999990*(q*q) ≤ w i)
    (upper : S N w ≤ 300000002*(N*(q*q)))
    (price : ∀ i, p i ≤ w i)
    (cutoff : ∀ i, G i = true ↔ w i ≤ 302000000*(q*q)) :
    100*Cover.discarded G ≤ N ∧
    S N (fun i => if G i then 0 else p i) ≤ 1812*(N*(q*q)) := by
  have term : ∀ i, (if G i then 0 else p i)+151*(299999990*(q*q)) ≤ 151*w i ∧
       1200*((if G i then 0 else 1)*(q*q))+299999990*(q*q) ≤ w i := by
    intro i
    have := price i
    have := lower i
    have ht := cutoff i
    have := Nat.zero_le (q*q)
    cases hh : G i
    · rw [hh] at ht; simp at ht; simp; constructor <;> omega
    · simp; constructor <;> omega
  have t1 := mono fun i => (term i).1
  have t2 := mono fun i => (term i).2
  rw [plus,const,left,Nat.mul_left_comm N 151,Nat.mul_left_comm N 299999990] at t1
  rw [plus,left,right,const,Nat.mul_left_comm N 299999990] at t2
  rw [show S N (fun i => w i) = S N w by rfl] at t1 t2
  constructor
  · have h0 : 0<q := by omega
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos h0 h0)
    rw [Nat.mul_comm _ (100*_ ),Nat.mul_comm (q*q) N,Nat.mul_assoc]
    unfold Cover.discarded
    omega
  · omega

theorem cut_arith {c x y z : Nat} (hq : 10000000000000000 ≤ q)
    (hv : q*(q*q) ≤ 2*v)
    (hx : x ≤ 4*(N*((q*q)*(q*q)))) (hy : y ≤ 1812*(N*(q*q)))
    (hz : z ≤ 302000000*(N*(q*q)))
    (ht : 2*(500*q)*T*c ≤ T*x+500*q*(500*q)*y+2*(500*q)*T*z) :
    50*c ≤ N*v := by
  obtain ⟨_,h1,h2⟩ := scale hq hv
  have ha := Nat.mul_le_mul_left N h1
  have hb := Nat.mul_le_mul_left N h2
  rw [Nat.mul_left_comm N 10000000000000000] at ha
  rw [Nat.mul_left_comm N 2, Nat.mul_left_comm N q] at hb
  have h3 := Nat.mul_le_mul_left (q*q) hy
  have h4 := Nat.mul_le_mul_left q hz
  rw [Nat.mul_left_comm (q*q) 1812,Nat.mul_left_comm (q*q) N] at h3
  rw [Nat.mul_left_comm q 302000000,Nat.mul_left_comm q N] at h4
  have e : ∀ a, 2*(500*q)*T*a=100000000000*(q*a) := by
    intro a
    rw [show 100000000000=2*500*T by rfl]; ac_rfl
  rw [e,e,show 500*q*(500*q)*y=250000*((q*q)*y) by
    rw [show 250000=500*500 by rfl]; ac_rfl] at ht
  unfold T at ht
  apply Nat.le_of_mul_le_mul_left _ (show 0<q by omega)
  rw [Nat.mul_left_comm q 50]
  omega

namespace Cover
variable (A : Cover N b v)
def Wt (r : Fin N) := weight (A.h r) (A.P T r)
def good (q : Nat) (r : Fin N) := decide (A.Wt r ≤ 302000000*(q*q))

theorem wt_total {E : Nat} (he : N=v*v+E)
    (h1 : 1000000000*((v+2)*((v+2)*E)) ≤ 1000000001*(N*(q*q)))
    (h2 : 1000000000*((v+E)*((v+2)*E)) ≤ 1000000001*(N*(q*q))) :
    S N A.Wt ≤ 300000002*(N*(q*q)) := by
  have h := A.h_sum he
  have p := A.price_sum he T
  unfold Wt weight
  rw [plus,left]
  rw [show S N (fun i => A.h i) = S N A.h by rfl,
    show S N (fun i => A.P T i) = S N (A.P T) by rfl]
  rw [show T+1=100000001 by rfl] at p
  have := Nat.zero_le (N*(q*q))
  omega

theorem from_weights {E a M : Nat} (hv : 0<v) (he : N=v*v+E)
    (hq : 10000000000000000 ≤ q) (cube : q*(q*q) ≤ 2*v)
    (e : 1+E ≤ 2*(q*q)) (low : 1000*(1+E) ≤ v)
    (h1 : 1000000000*((v+2)*((v+2)*E)) ≤ 1000000001*(N*(q*q)))
    (h2 : 1000000000*((v+E)*((v+2)*E)) ≤ 1000000001*(N*(q*q)))
    (ha : 0<a) (ha' : a ≤ v) (haM : 2*(q*q) ≤ a*M)
    (hm : 1000*(M*M+2) ≤ 5*v)
    (hd : 1000000*v*(a*((v+2)*((v+2)*E))) ≤ 3*(N*(v*v)))
    (hs : 1000*((v+2)*((v+2)*E)*(4*(v*v))) ≤ v*(N*(v*v))) :
    False := by
  have floor := fun r => row_floor hq cube e (A.slack_eq he r) (A.dual_price T q r)
  have upper := A.wt_total he h1 h2
  have pr : ∀ r, A.P T r ≤ A.Wt r := fun _ => Nat.le_add_left _ _
  have cutoff : ∀ i, A.good q i=true ↔ A.Wt i ≤ 302000000*(q*q) := by
    intro i; simp [good]
  obtain ⟨hf,hprice⟩ := discard_bound hq A.Wt (A.P T) (A.good q) floor upper pr cutoff
  have hl : ∀ r, A.good q r=true → 1000*S N (err A.B r) ≤ 31*v :=
    fun r h => row_slack hq cube e (A.slack_eq he r) (A.dual_price T q r) ((cutoff r).mp h)
  have hh : ∀ r, A.good q r=true → A.h r ≤ 2*(q*q) := by
    intro r h
    have ht := (cutoff r).mp h
    unfold Wt weight at ht
    omega
  have small : ∀ r, A.good q r=true → 2000*(1+A.h r) ≤ v := by
    intro r h
    have ht := hh r h
    have h0 : 0<q := by omega
    have := Nat.mul_pos h0 h0
    have := Nat.mul_le_mul_right (q*q) hq
    omega
  have hx : S N (fun r => if A.good q r then A.sqD r else 0) ≤ 4*(N*((q*q)*(q*q))) := by
    have term : ∀ r, (if A.good q r then A.sqD r else 0) ≤ 4*((q*q)*(q*q)) := by
      intro r
      split
      · rename_i h
        have t := Nat.le_trans (A.sq_bound r) (Nat.mul_le_mul (hh r h) (hh r h))
        rw [Nat.mul_mul_mul_comm 2 (q*q) 2] at t
        exact t
      · exact Nat.zero_le _
    have h := mono term
    rw [const,Nat.mul_left_comm N] at h
    exact h
  have hz : S N (fun r => if A.good q r then A.P T r else 0) ≤ 302000000*(N*(q*q)) := by
    have term : ∀ r, (if A.good q r then A.P T r else 0) ≤ A.Wt r := by
      intro r; split
      · exact pr r
      · exact Nat.zero_le _
    have ht := Nat.le_trans (mono term) upper
    have := Nat.zero_le (N*(q*q))
    omega
  have hc := cut_arith hq cube hx hprice hz (A.cut_bound (A.good q) T (500*q))
  exact A.regular_obstruction (A.good q) hv he low ha ha' hm hd hs small
    (fun r h => Nat.le_trans (hh r h) haM) hl hf hc

end Cover
end Light
