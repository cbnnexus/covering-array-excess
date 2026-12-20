import LightGlobal

/-!
A covering array in incidence form. Index its kv blocks by Fin b, grouped
by symbol column. Each row contains exactly one block of every group.
Coverage requires an occurrence of every pair from distinct groups.
-/
open Neighborhood
namespace Light
set_option maxHeartbeats 1200000
variable {N b v : Nat}

structure Cover (N b v : Nat) where
  B : Inc N b
  group : Fin b → Fin (v+2)
  blocks : b = (v+2)*v
  bin : ∀ r x, B r x ≤ 1
  alphabet : ∀ i, S b (fun x => if group x = i then 1 else 0) = v
  word : ∀ r i, S b (fun x => if group x = i then B r x else 0) = 1
  covers : ∀ x y, group x ≠ group y → 1 ≤ pairs B x y

theorem term_le {a : Nat} (f : Fin a → Nat) (i : Fin a) : f i ≤ S a f := by
  conv => lhs; rw [← oneIndex i f]
  apply mono
  intro j
  split <;> omega

theorem restrict_sum {a k : Nat} (g : Fin a → Fin k) (f : Fin a → Nat) :
    S k (fun i => S a (fun x => if g x = i then f x else 0)) = S a f := by
  rw [swap]
  apply eqS
  intro x
  exact oneIndex (g x) (fun _ => f x)

namespace Cover
variable (A : Cover N b v)
def base (x y : Fin b) := if A.group x = A.group y then 0 else 1
def e (x : Fin b) := d A.B x - v
def h (r : Fin N) := S b fun x => A.B r x * A.e x
def D (x y : Fin b) := pairs A.B x y - A.base x y - (if y=x then v else 0)

theorem width (r : Fin N) : S b (A.B r) = v+2 := by
  rw [← restrict_sum A.group]
  simp only [A.word,const,Nat.mul_one]

theorem self (r : Fin N) : meet A.B r r = v+2 := by
  rw [← A.width r]
  apply eqS
  intro x
  have h := A.bin r x
  rcases (show A.B r x = 0 ∨ A.B r x = 1 by omega) with he|he <;> simp [he]

theorem self_block (x : Fin b) : pairs A.B x x = d A.B x := by
  apply eqS
  intro r
  have h := A.bin r x
  rcases (show A.B r x = 0 ∨ A.B r x = 1 by omega) with he|he <;> simp [he]

theorem cross (r : Fin N) (y : Fin b) : app A.B A.base r y = v+1 := by
  have he : ∀ x, A.B r x * A.base x y + (if A.group x=A.group y then A.B r x else 0)
      = A.B r x := by
    intro x
    unfold base
    split <;> simp
  have h := eqS he
  rw [plus,A.word,A.width] at h
  unfold app
  omega

theorem group_pairs (x : Fin b) (i : Fin (v+2)) :
    S b (fun y => if A.group y=i then pairs A.B x y else 0) = d A.B x := by
  have he : ∀ y, (if A.group y=i then pairs A.B x y else 0) =
      S N (fun r => A.B r x * (if A.group y=i then A.B r y else 0)) := by
    intro y
    by_cases h : A.group y=i <;> simp [h,pairs,const]
  rw [eqS he,swap]
  simp only [left,A.word,Nat.mul_one,d]

theorem other (x : Fin b) (i : Fin (v+2)) (hne : A.group x ≠ i) :
    v + S b (fun y => if A.group y = i then A.D x y else 0) = d A.B x := by
  conv => lhs; lhs; rw [← A.alphabet i]
  rw [← A.group_pairs x i,← plus]
  apply eqS
  intro y
  by_cases hy : A.group y = i
  · have hx : A.group x ≠ A.group y := by rw [hy]; exact hne
    have hn : y ≠ x := fun h => hx (by rw [h])
    have h := A.covers x y hx
    simp only [D,base,if_neg hx,if_neg hn,if_pos hy]
    omega
  · simp [hy]

theorem size (x : Fin b) : v ≤ d A.B x := by
  obtain ⟨i,hi⟩ : ∃ i, A.group x ≠ i := by
    by_cases h : (A.group x).val = 0
    · exact ⟨⟨1,by omega⟩,fun he => by have : (A.group x).val=1 := congrArg Fin.val he; omega⟩
    · exact ⟨⟨0,by omega⟩,fun he => h (congrArg Fin.val he)⟩
  have := A.other x i hi
  omega

theorem size_e (x : Fin b) : d A.B x = v+A.e x := by
  have := A.size x
  unfold e
  omega

theorem same (x y : Fin b) (he : A.group x=A.group y) (hn : y≠x) :
    pairs A.B x y=0 := by
  let f := fun z => if A.group z=A.group y then pairs A.B x z else 0
  have step : ∀ z, (if x=z then f z else 0)+(if y=z then f z else 0) ≤ f z := by
    intro z
    by_cases h : x=z
    · subst z; simp [hn]
    · simp only [if_neg h,Nat.zero_add]; split <;> omega
  have h := mono step
  rw [plus,oneIndex,oneIndex] at h
  have h1 : f x = d A.B x := by simp [f,he,A.self_block]
  have h2 : f y = pairs A.B x y := by simp [f]
  have h3 : S b (fun i => f i) = d A.B x := A.group_pairs x _
  omega

theorem cells (x y : Fin b) :
    pairs A.B x y = (if y=x then v else 0)+A.base x y+A.D x y := by
  unfold D base
  by_cases h : y=x
  · subst y
    simp [A.self_block,A.size_e]; omega
  · by_cases hh : A.group x = A.group y
    · simp [hh,h]
    · have := A.covers x y hh
      simp only [if_neg h,if_neg hh]
      omega

theorem Dmin (x y : Fin b) : A.D x y ≤ A.e x := by
  by_cases h : A.group x=A.group y
  · by_cases hh : y=x
    · subst y; simp [D,base,A.self_block,e]
    · simp [D,A.same x y h hh]
  · have he := A.other x (A.group y) h
    have ht := term_le (fun z => if A.group z=A.group y then A.D x z else 0) y
    rw [if_pos rfl] at ht
    rw [A.size_e] at he
    omega

theorem Dsym (x y : Fin b) : A.D x y = A.D y x := by
  have he : pairs A.B x y = pairs A.B y x := eqS fun _ => Nat.mul_comm _ _
  unfold D base
  rw [he]
  have e1 : (if A.group x=A.group y then 0 else 1) = (if A.group y=A.group x then 0 else 1) := by
    split <;> split <;> omega
  have e2 : (if y=x then v else 0) = (if x=y then v else 0) := by split <;> split <;> omega
  rw [e1,e2]

theorem sumD (y : Fin b) : S b (fun x => A.D x y) = (v+2)*A.e y := by
  have hx : ∀ x, (if y=x then v else 0)+A.base x y+A.D x y = pairs A.B x y :=
    fun x => (A.cells x y).symm
  have h := eqS hx
  have diag : S b (fun x => if y=x then v else 0) = v := oneIndex y (fun _ => v)
  have hb : S b (fun x => A.base x y) + v = b := by
    have h1 : ∀ x, A.base x y+(if A.group x=A.group y then 1 else 0)=1 := by
      intro x; unfold base; split <;> rfl
    have h2 := eqS h1
    rw [plus,A.alphabet,const,Nat.mul_one] at h2
    exact h2
  have hp : S b (fun x => pairs A.B x y) = (v+2)*d A.B y := by
    unfold pairs
    rw [swap]
    simp only [right,A.width,left,d]
  rw [plus,plus,diag,hp,A.size_e,Nat.mul_add] at h
  have := A.blocks
  omega

theorem totalE {E : Nat} (he : N=v*v+E) :
    S b A.e = (v+2)*E := by
  have h := eqS (A.size_e)
  unfold d at h
  rw [swap,plus,const,eqS A.width,const] at h
  have t : N*(v+2) = b*v+(v+2)*E := by
    rw [A.blocks,he,Nat.add_mul,Nat.mul_assoc (v+2),Nat.mul_comm (v*v),Nat.mul_comm E]
  rw [show S b (fun i => A.e i) = S b A.e by rfl] at h
  omega

theorem totalD {E : Nat} (he : N=v*v+E) :
    S b (fun y => S b fun x => A.D x y) = (v+2)*((v+2)*E) := by
  rw [eqS A.sumD,left]
  exact congrArg _ (A.totalE he)

theorem row_agree (r : Fin N) :
    S N (meet A.B r) = (v+2)*v+A.h r := by
  unfold meet h
  rw [swap]
  have hx : ∀ x, S N (fun j => A.B r x*A.B j x) = A.B r x*(v+A.e x) := by
    intro x
    rw [left,← A.size_e]
    rfl
  rw [eqS hx]
  simp only [Nat.mul_add,plus,right,A.width]

theorem app_bound (r : Fin N) (y : Fin b) : app A.B A.D r y ≤ A.h r :=
  mono fun x => Nat.mul_le_mul_left _ (A.Dmin x y)

def H (a : Nat) (r : Fin N) (x : Fin b) := if A.e x < a then 0 else A.B r x
def L (a : Nat) (r : Fin N) (x : Fin b) := if A.e x < a then A.B r x else 0
def D0 (a : Nat) (x y : Fin b) := if A.e y < a then A.D x y else 0

theorem Hle (a : Nat) (r : Fin N) (x : Fin b) : A.H a r x ≤ A.B r x := by
  unfold H; split <;> omega

theorem Lle (a : Nat) (r : Fin N) (x : Fin b) : A.L a r x ≤ A.B r x := by
  unfold L; split <;> omega

theorem partition (a : Nat) (r s : Fin N) :
    meet (A.H a) r s + meet (A.L a) r s = meet A.B r s := by
  unfold meet
  rw [← plus]
  apply eqS
  intro x
  by_cases h : A.e x < a <;> simp [H,L,h]

theorem keep (a : Nat) (y : Fin b) :
    (∀ i, A.L a i y=0) ∨ (∀ x, A.D0 a x y=A.D x y) := by
  by_cases h : A.e y < a
  · right; simp [D0,h]
  · left; simp [L,h]

theorem smallH (a : Nat) (r : Fin N) : a*meet (A.H a) r r ≤ A.h r := by
  unfold meet h
  rw [← left]
  apply mono
  intro x
  have he := A.bin r x
  by_cases hl : A.e x < a
  · simp [H,hl]
  · rcases (show A.B r x=0 ∨ A.B r x=1 by omega) with hh|hh <;>
      simp [H,hl,hh] <;> omega

theorem squareD {E : Nat} (he : N=v*v+E) (a : Nat) :
    dsq (A.D0 a) ≤ a*((v+2)*((v+2)*E)) := by
  rw [← A.totalD he]
  unfold dsq sq
  simp only [← left]
  apply mono
  intro y
  apply mono
  intro x
  have h : A.D x y ≤ A.e y := by rw [A.Dsym]; exact A.Dmin y x
  by_cases hl : A.e y < a
  · simp only [D0,if_pos hl]
    exact Nat.mul_le_mul_right _ (by omega)
  · simp [D0,hl]

end Cover
end Light
