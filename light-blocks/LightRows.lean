import LightProjection

open Neighborhood
namespace Light
set_option maxHeartbeats 1500000
variable {N b v : Nat}

theorem enumerate (p : Fin N → Bool) :
    ∃ n, ∃ q : Fin n → Fin N, (∀ i j, q i=q j → i=j) ∧ (∀ i, p (q i) = true) ∧
      (∀ f : Fin N → Nat, S n (fun i => f (q i)) = S N (fun i => if p i then f i else 0)) := by
  induction N with
  | zero => exact ⟨0,id,fun _ _ h => h,fun i => Fin.elim0 i,fun _ => rfl⟩
  | succ N ih =>
    obtain ⟨n,q,inj,yes,all⟩ := ih (fun i => p i.castSucc)
    cases h : p (Fin.last N) with
    | false =>
      refine ⟨n,fun i => (q i).castSucc,?_,yes,?_⟩
      · intro i j he
        exact inj i j (Fin.ext (congrArg (@Fin.val (N+1)) he))
      · intro f
        simp only [S,h]
        simpa using all (fun i => f i.castSucc)
    | true =>
      let u : Fin (n+1) → Fin (N+1) := Fin.lastCases (Fin.last N) (fun i => (q i).castSucc)
      have z : u (Fin.last n) = Fin.last N := by simp [u]
      have c : ∀ i : Fin n, u i.castSucc = (q i).castSucc := by intro i; simp [u]
      refine ⟨n+1,u,?_,?_,?_⟩
      · intro i j
        induction i using Fin.lastCases <;> induction j using Fin.lastCases
        · exact fun _ => rfl
        · intro he; rw [z,c] at he; have hh := congrArg Fin.val he; simp at hh; omega
        · intro he; rw [z,c] at he; have hh := congrArg Fin.val he; simp at hh; omega
        · intro he
          rw [c,c] at he
          exact congrArg Fin.castSucc (inj _ _ (Fin.ext (congrArg (@Fin.val (N+1)) he)))
      · intro i
        induction i using Fin.lastCases
        · rw [z,h]
        · rw [c]; exact yes _
      · intro f
        simp only [S,z,h,c,ite_true]
        exact congrArg (fun a => a+f (Fin.last N)) (all (fun i => f i.castSucc))

namespace Cover
variable (A : Cover N b v) (G : Fin N → Bool)
def adjacent (r s : Fin N) := G r && G s && decide (meet A.B r s = 2)
def degree (r : Fin N) := S N fun s => if A.adjacent G r s then 1 else 0
def discarded := S N fun r => if G r then 0 else 1
def cutRow (r : Fin N) := S N fun s =>
  if G s then 0 else meet A.B r s * (meet A.B r s-1)
def cut := S N fun r => if G r then A.cutRow G r else 0

theorem adj (r s : Fin N) :
    A.adjacent G r s = true ↔ G r=true ∧ G s=true ∧ meet A.B r s=2 := by
  simp [adjacent,and_assoc]

theorem sym (r s : Fin N) : A.adjacent G r s=A.adjacent G s r := by
  unfold adjacent
  rw [symmetric A.B r s,Bool.and_comm (G r)]

theorem regular (r : Fin N) (hr : A.degree G r ≠ 0) : G r=true := by
  by_cases h : G r=true
  · exact h
  · apply False.elim
    apply hr
    simp [degree,adjacent,h,const]

theorem lists :
    ∃ q : (r : Fin N) → Fin (A.degree G r) → Fin N,
      (∀ r i j, q r i = q r j → i=j) ∧
      (∀ r i, A.adjacent G r (q r i)=true) ∧
      (∀ r (f : Fin N → Nat), S (A.degree G r) (fun i => f (q r i)) =
        S N (fun s => if A.adjacent G r s then f s else 0)) := by
  have per : ∀ r, ∃ u : Fin (A.degree G r) → Fin N,
      (∀ i j, u i = u j → i=j) ∧ (∀ i, A.adjacent G r (u i)=true) ∧
      (∀ f : Fin N → Nat, S (A.degree G r) (fun i => f (u i)) =
        S N (fun s => if A.adjacent G r s then f s else 0)) := by
    intro r
    obtain ⟨n,u,inj,yes,all⟩ := enumerate (A.adjacent G r)
    have h : n=A.degree G r := by
      have he := all (fun _ => 1)
      rw [const,Nat.mul_one] at he
      exact he
    subst n
    exact ⟨u,inj,yes,all⟩
  exact ⟨fun r => Classical.choose (per r),fun r => (Classical.choose_spec (per r)).1,
    fun r => (Classical.choose_spec (per r)).2.1, fun r => (Classical.choose_spec (per r)).2.2⟩

theorem zeros (r : Fin N) :
    2*S N (dis A.B r) ≤ S N (err A.B r) := by
  rw [← left]
  apply mono
  intro s
  unfold dis err
  by_cases hh : r=s
  · subst s; simp [A.self]
  · by_cases h : meet A.B r s = 0
    · simp [h,hh,loss]
    · simp [h]

theorem posSum {E : Nat} (he : N=v*v+E) (r : Fin N) :
    S N (pos A.B r) + E = 2*v + A.h r + S N (dis A.B r) := by
  have t : ∀ s, pos A.B r s + 1 = meet A.B r s + dis A.B r s := by
    intro s; unfold pos dis; split <;> omega
  have h := eqS t
  rw [plus,const,Nat.mul_one,plus,A.row_agree,Nat.add_mul] at h
  rw [show S N (fun i => pos A.B r i) = S N (pos A.B r) by rfl,
      show S N (fun i => dis A.B r i) = S N (dis A.B r) by rfl] at h
  omega

theorem degree_le {E : Nat} (he : N=v*v+E) (hv : 0<v) (r : Fin N)
    (hh : G r=true → 2000*(1+A.h r) ≤ v)
    (hl : G r=true → 1000*S N (err A.B r) ≤ 31*v) :
    25*A.degree G r ≤ 26*v := by
  by_cases hr : A.degree G r=0
  · rw [hr]; simp
  have g := A.regular G r hr
  have t : ∀ s, (if A.adjacent G r s then 1 else 0) +
      (if r=s then v+1 else 0) ≤ pos A.B r s := by
    intro s
    unfold pos
    by_cases h : r=s
    · subst s; simp [A.self,adjacent,Nat.ne_of_gt hv]
    · rw [if_neg h]
      split
      · rename_i ha; rw [((A.adj G r s).mp ha).2.2]; decide
      · exact Nat.zero_le _
  have ht := mono t
  rw [plus,oneIndex r (fun _ => v+1)] at ht
  change A.degree G r + (v+1) ≤ S N (pos A.B r) at ht
  have := hh g
  have := hl g
  have := A.posSum he r
  have := A.zeros r
  omega

theorem excess_each (m : Nat) (h : m≠2) : m ≤ 1+loss m := by
  by_cases h0 : m≤1
  · omega
  · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show 3≤m by omega)
    subst m
    unfold loss
    rw [show 3+a-1=2+a by omega,Nat.add_mul,Nat.mul_add a,Nat.mul_comm a 2]
    have := Nat.zero_le (a*a)
    omega

theorem degree_low {E : Nat} (he : N=v*v+E) (r : Fin N) (hr : G r=true) :
    v ≤ A.degree G r + (1+E) + S N (err A.B r) + A.cutRow G r := by
  have t : ∀ s, meet A.B r s ≤ 1 + (if r=s then v+1 else 0) +
      (if A.adjacent G r s then 1 else 0) + err A.B r s +
      (if G s then 0 else meet A.B r s * (meet A.B r s-1)) := by
    intro s
    by_cases hs : r=s
    · subst s; rw [A.self,if_pos rfl]; omega
    · simp only [err,if_neg hs]
      by_cases hm : meet A.B r s = 2
      · cases hg : G s <;> simp [adjacent,hr,hg,hm,loss]
      · have := excess_each _ hm
        omega
  have ht := mono t
  rw [A.row_agree,plus,plus,plus,plus,const,Nat.mul_one,oneIndex r (fun _ => v+1),
      Nat.add_mul] at ht
  change _ ≤ N+(v+1)+A.degree G r + S N (err A.B r) + A.cutRow G r at ht
  omega

theorem many {E : Nat} (he : N=v*v+E) (low : 1000*(1+E) ≤ v)
    (hl : ∀ r, G r=true → 1000*S N (err A.B r) ≤ 31*v)
    (hf : 100*discarded G ≤ N) (hc : 50*A.cut G ≤ N*v) :
    920*(N*v) ≤ 1000*S N (A.degree G) := by
  have row : ∀ r, 968*v ≤ 1000*A.degree G r +
      1000*(if G r then A.cutRow G r else 0) + 1000*((if G r then 0 else 1)*v) := by
    intro r
    cases h : G r with
    | true =>
      have := hl r h
      have := A.degree_low G he r h
      simp only [ite_true,Nat.zero_mul]
      omega
    | false => simp; omega
  have t := mono row
  rw [const,plus,plus,left,left,left,right,Nat.mul_left_comm N] at t
  change _ ≤ 1000*S N (A.degree G)+1000*A.cut G+1000*(discarded G*v) at t
  have ht := Nat.mul_le_mul_right v hf
  rw [Nat.mul_assoc] at ht
  have := Nat.zero_le (N*v)
  omega

theorem mean_bound {E a : Nat} (he : N=v*v+E) (ha : a ≤ v)
    (deg : ∀ r, 25*A.degree G r ≤ 26*v)
    (q : (r : Fin N) → Fin (A.degree G r) → Fin N)
    (listsum : ∀ r (f : Fin N → Nat), S (A.degree G r) (fun i => f (q r i)) =
        S N (fun s => if A.adjacent G r s then f s else 0)) :
    means (A.L a) (A.D0 a) (A.degree G) q ≤ (v+2)*((v+2)*E)*(4*(v*v)) := by
  rw [← A.totalD he,← right]
  apply mono
  intro y
  by_cases h : A.e y < a
  · simp only [D0,if_pos h]
    apply Nat.mul_le_mul_left
    have ht : ∀ r, loadY (A.L a) (A.degree G) q y r =
        S N (fun s => if A.adjacent G r s then A.B s y else 0) := by
      intro r
      simp only [loadY,d,slice,L,if_pos h]
      exact listsum r (fun i => A.B i y)
    rw [eqS ht,swap]
    have step : ∀ s, S N (fun r => if A.adjacent G r s then A.B s y else 0) ≤
        2*v*A.B s y := by
      intro s
      have h1 : ∀ r, (if A.adjacent G r s then A.B s y else 0) =
          (if A.adjacent G s r then 1 else 0)*A.B s y := by
        intro r; rw [A.sym G r s]; split <;> simp
      rw [eqS h1,right]
      have := deg s
      exact Nat.mul_le_mul_right _ (show A.degree G s ≤ 2*v by omega)
    have h2 := mono step
    rw [left] at h2
    apply Nat.le_trans h2
    change 2*v*d A.B y ≤ _
    rw [A.size_e]
    have h3 := Nat.mul_le_mul_left (2*v) (show v+A.e y ≤ 2*v by omega)
    rw [Nat.mul_mul_mul_comm 2 v 2 v] at h3
    exact h3
  · simp [D0,h,const]


/-- A finite theorem for arbitrary covering arrays. The row bounds are
    exactly the interface with the weighted-pair part of the argument. -/
theorem regular_obstruction {E a M : Nat} (hv : 0 < v) (he : N=v*v+E)
    (low : 1000*(1+E) ≤ v)
    (ha : 0<a) (ha' : a ≤ v) (hm : 1000*(M*M+2) ≤ 5*v)
    (hd : 1000000*v*(a*((v+2)*((v+2)*E))) ≤ 3*(N*(v*v)))
    (hs : 1000*((v+2)*((v+2)*E)*(4*(v*v))) ≤ v*(N*(v*v)))
    (hh : ∀ r, G r=true → 2000*(1+A.h r) ≤ v)
    (mh : ∀ r, G r=true → A.h r ≤ a*M)
    (hl : ∀ r, G r=true → 1000*S N (err A.B r) ≤ 31*v)
    (hf : 100*discarded G ≤ N) (hc : 50*A.cut G ≤ N*v) :
    False := by
  obtain ⟨q,inj,adj,ls⟩ := A.lists G
  have hN : 0<N := by have := Nat.mul_pos hv hv; omega
  have deg := fun r => A.degree_le G he hv r (hh r) (hl r)
  have hr : ∀ r, G r=true → S N (pos A.B r) ≤ 3*v := by
    intro r h
    have := A.posSum he r
    have := A.zeros r
    have := hl r h
    have := hh r h
    omega
  have nb := fun r i => ((A.adj G r (q r i)).mp (adj r i)).2
  apply degree_obstruction A.B (A.L a) A.D (A.degree G) q hv hN (show v ≤ v+2 by omega)
    A.blocks (A.H a) A.base (A.D0 a) A.width inj A.bin (A.Lle a) (A.Hle a)
    (A.partition a) A.cells A.cross A.self A.size (fun r i => (nb r i).2) deg
    _ _ (fun r i => hl _ (nb r i).1) _ (fun r h => hr r (A.regular G r h))
    (fun r i => hr _ (nb r i).1) (A.keep a)
    (Nat.le_trans (Nat.mul_le_mul_left _ (A.squareD he a)) hd)
    (Nat.le_trans (Nat.mul_le_mul_left _ (A.mean_bound G he ha' deg q ls)) hs)
    (A.many G he low hl hf hc)
  · intro r i
    have h := Nat.le_of_mul_le_mul_left
      (Nat.le_trans (A.smallH a (q r i)) (mh _ (nb r i).1)) ha
    have := Nat.mul_le_mul h h
    omega
  · intro r h
    have := A.zeros r
    have := hl _ (A.regular G r h)
    omega
  · intro r h y
    have := hh _ (A.regular G r h)
    have := A.app_bound r y
    omega

#print axioms regular_obstruction
end Cover
end Light
