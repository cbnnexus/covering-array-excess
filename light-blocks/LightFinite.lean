import LightScalar
open Neighborhood
namespace Light
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {v q E N b : Nat}

/-- A product bound for two factors each at most (1+10^-12) times v
    and a third factor E at most (1+10^-10) times q². -/
theorem product_budget {x y : Nat} (n : N=v*v+E)
    (hx : 1000000000000*x ≤ 1000000000001*v)
    (hy : 1000000000000*y ≤ 1000000000001*v)
    (e : 10000000000*E ≤ 10000000001*(q*q)) :
    1000000000*(x*(y*E)) ≤ 1000000001*(N*(q*q)) := by
  have t := Nat.mul_le_mul hx (Nat.mul_le_mul hy e)
  rw [Nat.mul_mul_mul_comm 1000000000000 y,
      Nat.mul_mul_mul_comm 1000000000001 v 10000000001,
      Nat.mul_mul_mul_comm 1000000000000 x,
      Nat.mul_mul_mul_comm 1000000000001 v,← Nat.mul_assoc v v] at t
  have h := Nat.mul_le_mul_right (q*q) (show v*v ≤ N by omega)
  have := Nat.zero_le (N*(q*q))
  omega

theorem parameters (hq : 10000000000000000 ≤ q) (hv : q*(q*q) ≤ 2*v) :
    ∃ a M, 0<a ∧ a≤v ∧ 1000000*a ≤ q ∧ 2*(q*q) ≤ a*M ∧ 1000*(M*M+2) ≤ 5*v := by
  let a := q/1000000
  have lo : q ≤ 2000000*a := by dsimp only [a]; omega
  have hi : 1000000*a ≤ q := Nat.mul_div_le _ _
  have h1 := Nat.mul_le_mul_right q (show 1≤q by omega)
  rw [Nat.one_mul] at h1
  have h2 := Nat.mul_le_mul_right (q*q) hq
  refine ⟨a,4000000*q,by omega,by omega,hi,?_,?_⟩
  · have h := Nat.mul_le_mul_left (2*q) lo
    rw [Nat.mul_assoc 2 q q] at h
    rw [show 2*q*(2000000*a)=a*(4000000*q) by
      rw [show 4000000=2*2000000 by rfl]; ac_rfl] at h
    exact h
  · rw [Nat.mul_mul_mul_comm 4000000 q 4000000]
    omega

theorem d_budget {a : Nat} (ha : 1000000*a ≤ q)
    (hv : q*(q*q) ≤ 2*v)
    (h : 1000000000*((v+2)*((v+2)*E)) ≤ 1000000001*(N*(q*q))) :
    1000000*v*(a*((v+2)*((v+2)*E))) ≤ 3*(N*(v*v)) := by
  let J := (v+2)*((v+2)*E)
  have h1 := Nat.mul_le_mul ha (Nat.le_refl J)
  have h2 := Nat.mul_le_mul_left q h
  rw [Nat.mul_left_comm q 1000000000,Nat.mul_left_comm q 1000000001,
      Nat.mul_left_comm q N] at h2
  have h3 := Nat.mul_le_mul_left N hv
  rw [Nat.mul_left_comm N 2] at h3
  have h4 : 1000000*a*J ≤ 3*(N*v) := by
    have := Nat.zero_le (N*v)
    dsimp only [J] at *
    omega
  have t := Nat.mul_le_mul_left v h4
  rw [Nat.mul_left_comm v 3,Nat.mul_left_comm v N] at t
  change 1000000*v*(a*J) ≤ _
  rw [show 1000000*v*(a*J) = v*(1000000*a*J) by ac_rfl]
  exact t

theorem mean_budget (hq : 10000000000000000 ≤ q) (hv : q*(q*q) ≤ 2*v)
    (h : 1000000000*((v+2)*((v+2)*E)) ≤ 1000000001*(N*(q*q))) :
    1000*((v+2)*((v+2)*E)*(4*(v*v))) ≤ v*(N*(v*v)) := by
  have t := Nat.mul_le_mul_right (q*q) hq
  have u := Nat.mul_le_mul_left N (show 5000000000000000*(q*q) ≤ v by omega)
  rw [Nat.mul_left_comm N 5000000000000000,Nat.mul_comm N v] at u
  have hx : 4000*((v+2)*((v+2)*E)) ≤ v*N := by
    have := Nat.zero_le (N*(q*q))
    omega
  have ht := Nat.mul_le_mul_right (v*v) hx
  rw [Nat.mul_assoc v N] at ht
  rw [show 1000*((v+2)*((v+2)*E)*(4*(v*v))) = 4000*((v+2)*((v+2)*E))*(v*v) by
    rw [show 4000=1000*4 by rfl]; ac_rfl]
  exact ht

theorem coefficient (A : Cover N b v) (n : N=v*v+E)
    (hq : 10000000000000000 ≤ q) (hv : q*(q*q) ≤ 2*v) :
    10000000001*(q*q) < 10000000000*E := by
  apply Nat.lt_of_not_le
  intro bad
  have h0 : 0<q := by omega
  have h1 := Nat.mul_pos h0 h0
  have h2 := Nat.mul_le_mul_right (q*q) hq
  have h3 : 1000000000000*(v+2) ≤ 1000000000001*v := by omega
  have h4 : 1000000000000*(v+E) ≤ 1000000000001*v := by omega
  have x := product_budget n h3 h3 bad
  have y := product_budget n h4 h3 bad
  obtain ⟨a,M,ha,ha',hca,ham,hm⟩ := parameters hq hv
  exact A.from_weights (by omega) n hq hv (by omega) (by omega) x y ha ha' ham hm
    (d_budget hca hv x) (mean_budget hq hv x)
#print axioms coefficient

def cube (x : Nat) := x*(x*x)
theorem cube_mul (x y : Nat) : cube (x*y) = cube x*cube y := by
  unfold cube; ac_rfl

theorem mono_cube {x y : Nat} (h : x ≤ y) : cube x ≤ cube y :=
  Nat.mul_le_mul h (Nat.mul_le_mul h h)

theorem some_root (n : Nat) : ∃ q, cube q ≤ n ∧ n < cube (q+1) := by
  induction n with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨q,h1,h2⟩ := ih
    by_cases h : n+1 < cube (q+1)
    · exact ⟨q,by omega,h⟩
    · have h3 : cube (q+1) < cube (q+1+1) :=
        Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_succ_self _)
          (Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_succ_self _) (Nat.lt_succ_self _))
      exact ⟨q+1,by omega,by omega⟩

theorem root_bound (hq : 10000000000000000 ≤ q) (hi : 2*v < cube (q+1)) :
    200000000000000*v ≤ 100000000000001*cube q := by
  have h := Nat.mul_le_mul_right (q*q) hq
  have t := Nat.mul_le_mul_right q (show 1≤q by omega)
  rw [Nat.one_mul] at t
  unfold cube at *
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at hi
  omega

theorem comparison (hq : 10000000000000000 ≤ q) (hi : 2*v < cube (q+1))
    (hc : 10000000001*(q*q) < 10000000000*E) :
    15874010520682*15874010520682*15874010520682*(v*v) <
      1000000000000000000000000000000000000000*cube E := by
  have hr := root_bound hq hi
  have h1 := Nat.mul_le_mul hr hr
  rw [Nat.mul_mul_mul_comm 200000000000000 v 200000000000000,
      Nat.mul_mul_mul_comm 100000000000001 (cube q) 100000000000001] at h1
  have h2 := mono_cube (Nat.le_of_lt hc)
  rw [cube_mul,cube_mul,cube_mul] at h2
  have h3 := Nat.mul_pos (show 0<q by omega)
    (Nat.mul_pos (show 0<q by omega) (show 0<q by omega))
  have hh : 0 < cube q*cube q := Nat.mul_pos h3 h3
  rw [show cube 10000000001=1000000000300000000030000000001 by rfl,
      show cube 10000000000=1000000000000000000000000000000 by rfl] at h2
  omega

theorem size_min (A : Cover N b v) : v*v ≤ N := by
  have ht := mono A.size
  unfold d at ht
  rw [const,swap,eqS A.width,const] at ht
  have he := A.blocks
  apply Nat.le_of_mul_le_mul_left _ (show 0<v+2 by omega)
  rw [← Nat.mul_assoc,← he,Nat.mul_comm (v+2) N]
  exact ht

/-- Rational majorant of the requested coefficient, cubed.
    There is no excess parameter or balance hypothesis in this statement. -/
theorem finite_bound (A : Cover N b v)
    (hv : 1000000000000000000000000000000000000000000000000 ≤ v) :
    15874010520682*15874010520682*15874010520682*(v*v) <
      1000000000000000000000000000000000000000*cube (N-v*v) := by
  obtain ⟨q,hq,hi⟩ := some_root (2*v)
  have h : 10000000000000000 ≤ q := by
    by_cases hl : q+1 ≤ 10000000000000000
    · have hc := mono_cube hl
      rw [show cube 10000000000000000 =
         1000000000000000000000000000000000000000000000000 by rfl] at hc
      omega
    · omega
  have hs := size_min A
  have n : N=v*v+(N-v*v) := by omega
  exact comparison h hi (coefficient A n h hq)

/-- 1.5874010519682 exceeds the cube root of four. Adding 10^-10
    changes its scaled numerator by 1000. -/
theorem rounding :
    4*cube 10000000000000 < cube 15874010519682 ∧
    15874010519682+1000=15874010520682 ∧
    cube 10000000000000=1000000000000000000000000000000000000000 := by decide

#print axioms rounding
#print axioms finite_bound
end Light
