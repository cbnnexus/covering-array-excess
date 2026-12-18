import WeightedPairs
/-!
# The case k = v+2

The two polynomial identities are coefficient certificates. Every monomial
in correction, positive and surplus has nonnegative coefficient.
cube_bound gives an intermediate estimate. The finite check below 125 and
its large-v complement give unit_bound, then sharpen_identity removes 40v.
-/
namespace CoveringArrayLowerBound
set_option maxHeartbeats 3000000
def correction (w e : Nat) : Nat :=
    18 + 37*w + 40*w^2 + 59*w^3 + 43*w^4 + 14*w^5 + 1*w^6 +
    66*e + 169*w*e + 182*w^2*e + 89*w^3*e + 20*w^4*e + 2*w^5*e +
    38*e^2 + 65*w*e^2 + 41*w^2*e^2 + 11*w^3*e^2 + 1*w^4*e^2
def positive (w e : Nat) : Nat :=
    648 + 1908*w + 2556*w^2 + 3280*w^3 + 3336*w^4 + 1724*w^5 + 372*w^6 +
    2556*e + 8750*w*e + 12500*w^2*e + 9436*w^3*e + 3976*w^4*e + 990*w^5*e + 144*w^6*e +
    2038*e^2 + 5977*w*e^2 + 7111*w^2*e^2 + 4412*w^3*e^2 + 1474*w^4*e^2 + 259*w^5*e^2 + 25*w^6*e^2 +
    380*e^3 + 1030*w*e^3 + 1060*w^2*e^3 + 520*w^3*e^3 + 120*w^4*e^3 + 10*w^5*e^3
theorem cube_identity {v w e d : Nat} (hw : v=w+1) (hd : v=d+e+1) :
    let n := v*v+e
    let x := (v+2)*e*(v+e)
    n*(2*d*n+2*x)*(2*d*n+2*x)+correction w e*(e^3+10*v*e+40*v) =
    (v+2)*(v+1)*e*(2*d*n*n+x*n+x*x)+positive w e+correction w e*(4*v^2) := by
  unfold correction positive
  grind

theorem cube_bound {N v : Nat} {A : Fin N → Fin (v+2) → Fin v}
    (hCA : IsCoveringArray N (v+2) v A) (hv : 1 ≤ v) :
    v*v ≤ N ∧ 4*v^2 ≤ (N-v*v)^3 + 10*v*(N-v*v)+40*v := by
  have hn := ca_size_ge_v_sq A hCA (by omega)
  refine ⟨hn, ?_⟩
  let E := N-v*v
  have hN : N=v*v+E := by unfold E; omega
  by_cases h : v ≤ E+2
  · have ht := Nat.mul_le_mul_left (4*v) h
    change 4*v^2 ≤ E^3+10*v*E+40*v
    grind
  let d := v-E-1
  have hd : v=d+E+1 := by unfold d; omega
  have hΔ : d+(N-1)=(v+2)*(v-1) := by
    have ht := Nat.mul_pos hv hv
    have he : N-1+1=N := by omega
    have hw : v-1+1=v := by omega
    grind
  have hb := weighted_pairs A hCA (by omega) hv hN hΔ (by omega)
  rw [show v+2-1=v+1 by omega] at hb
  have hi := cube_identity (show v=v-1+1 by omega) hd
  dsimp only at hi
  rw [← hN] at hi
  have hp : 0 < positive (v-1) E := by unfold positive; omega
  change 4*v^2 ≤ E^3+10*v*E+40*v
  by_cases hm : 4*v^2 ≤ E^3+10*v*E+40*v
  · exact hm
  · have hc := Nat.mul_le_mul_left (correction (v-1) E) (Nat.le_of_not_ge hm)
    omega


theorem cubic_limit (a b : Nat) (_hb : 0 < b) (hab : a^3 < 4*b^3) :
    ∃ v0 : Nat, ∀ v N : Nat, v0 ≤ v → ∀ A : Fin N → Fin (v+2) → Fin v,
      IsCoveringArray N (v+2) v A → v*v ≤ N ∧ a^3*v^2 ≤ b^3*(N-v*v)^3 := by
  let t := 60*b^3+1
  refine ⟨t^3, ?_⟩
  intro v N hv A hCA
  have ht : 1 ≤ t := by unfold t; omega
  have ht3 : t ≤ t^3 := by
    have hh := Nat.mul_le_mul (Nat.mul_le_mul ht ht) (Nat.le_refl t)
    simpa [Nat.pow_succ] using hh
  have htv := Nat.le_trans ht3 hv
  have h1 : 1 ≤ v := by omega
  have ⟨hn,hc⟩ := cube_bound hCA h1
  refine ⟨hn, ?_⟩
  let E := N-v*v
  change 4*v^2 ≤ E^3+10*v*E+40*v at hc
  change a^3*v^2 ≤ b^3*E^3
  apply Classical.byContradiction; intro bad
  have he : E^3 < 4*v^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=b^3)
    have := Nat.mul_le_mul_right (v^2) (Nat.le_of_lt hab)
    grind
  have hk : t*E < 2*v := by
    apply Nat.lt_of_not_ge; intro hh
    have hu := Nat.mul_le_mul (Nat.mul_le_mul hh hh) hh
    have hl := Nat.mul_le_mul hv (Nat.le_of_lt he)
    have hpos := Nat.mul_pos (Nat.mul_pos h1 h1) h1
    grind
  have hs : b^3*(10*E+40) ≤ v := by
    have hl : (60*b^3+1)*E < 2*v := hk
    unfold t at htv
    grind
  have hleft := Nat.mul_le_mul_right (v^2) (show a^3+1 ≤ 4*b^3 by omega)
  have hright := Nat.mul_le_mul_left (b^3) hc
  have hslack := Nat.mul_le_mul_right v hs
  grind

def finiteOK (v e : Nat) : Bool :=
  let n := v*v+e
  let d := v-e-1
  let x := (v+2)*e*(v+e)
  decide (v < 5 ∨ v*v ≤ e^3 ∨
    (e+3 ≤ v ∧ (v+2)*(v+1)*e*(2*d*n*n+x*n+x*x) < n*(2*d*n+2*x)*(2*d*n+2*x)))

set_option maxRecDepth 8000 in
theorem small_table : (List.range 125).all (fun v =>
    (List.range 25).all (fun e => finiteOK v e)) = true := by decide

theorem unit_bound {N v : Nat} {A : Fin N → Fin (v+2) → Fin v}
    (hCA : IsCoveringArray N (v+2) v A) (hv : 5 ≤ v) :
    v*v ≤ N ∧ v*v ≤ (N-v*v)^3 := by
  have ⟨hn,hc⟩ := cube_bound hCA (by omega)
  refine ⟨hn, ?_⟩
  let e := N-v*v
  have hN : N=v*v+e := by unfold e;omega
  change 4*v^2 ≤ e^3+10*v*e+40*v at hc
  change v*v ≤ e^3
  apply Classical.byContradiction; intro bad
  by_cases hbig : 125 ≤ v
  · have h1 : v ≤ 5*e := by
      apply Nat.le_of_mul_le_mul_left (c:=v) _ (by omega)
      have ht := Nat.mul_le_mul_right v (show 40 ≤ v by omega)
      grind
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h1
    have h3 := Nat.mul_le_mul_right (v*v) hbig
    grind
  have he : e < 25 := by
    apply Nat.lt_of_not_ge; intro hh
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul hh hh) hh
    have h3 := Nat.mul_self_le_mul_self (show v ≤ 124 by omega)
    grind
  have hf := List.all_eq_true.mp (List.all_eq_true.mp small_table v
    (List.mem_range.mpr (by omega))) e (List.mem_range.mpr he)
  simp only [finiteOK,decide_eq_true_eq] at hf
  have hh := (hf.resolve_left (by omega)).resolve_left bad
  let d := v-e-1
  have hd : v=d+e+1 := by unfold d; omega
  have hΔ : d+(N-1)=(v+2)*(v-1) := by
    have ht := Nat.mul_pos (show 0<v by omega) (show 0<v by omega)
    have heq : N-1+1=N := by omega
    have hw : v-1+1=v := by omega
    grind
  have hb := weighted_pairs A hCA (by omega) (by omega) hN hΔ (by omega)
  rw [show v+2-1=v+1 by omega,hN] at hb
  exact Nat.not_lt_of_le hb hh.2


def surplus (w e : Nat) : Nat :=
    722800 + 888020*w + 453372*w^2 + 123216*w^3 + 18816*w^4 + 1532*w^5 + 52*w^6 +
    159300*e + 355350*w*e + 260908*w^2*e + 91972*w^3*e + 17176*w^4*e + 1646*w^5*e + 64*w^6*e +
    471750*e^2 + 450145*w*e^2 + 174939*w^2*e^2 + 35276*w^3*e^2 + 3874*w^4*e^2 + 219*w^5*e^2 + 5*w^6*e^2 +
    95700*e^3 + 77990*w*e^3 + 25220*w^2*e^3 + 4040*w^3*e^3 + 320*w^4*e^3 + 10*w^5*e^3

theorem sharpen_identity {v w e : Nat} (hw : v=w+5) :
    positive (w+4) e + 20*v^6*(2*v) =
    40*v*correction (w+4) e + 20*v^6*(e*e) + surplus w e := by
  rw [hw]
  unfold positive correction surplus
  grind

/-- The main explicit cubic estimate for all v ≥ 4. -/
theorem sharp_cube {N v : Nat} {A : Fin N → Fin (v+2) → Fin v}
    (hCA : IsCoveringArray N (v+2) v A) (hv : 4 ≤ v) :
    v*v ≤ N ∧ 4*v^2 ≤ (N-v*v)^3 + 10*v*(N-v*v) := by
  have hn := ca_size_ge_v_sq A hCA (by omega)
  refine ⟨hn, ?_⟩
  let e := N-v*v
  have hN : N=v*v+e := by unfold e; omega
  change 4*v^2 ≤ e^3+10*v*e
  by_cases hh : v ≤ e+2
  · have ht := Nat.mul_le_mul_left v (show 4*v ≤ 10*e by omega)
    grind
  let d := v-e-1
  have hd : v=d+e+1 := by unfold d; omega
  have hΔ : d+(N-1)=(v+2)*(v-1) := by
    have ht := Nat.mul_pos (show 0<v by omega) (show 0<v by omega)
    have he : N-1+1=N := by omega
    have hw : v-1+1=v := by omega
    grind
  have hb := weighted_pairs A hCA (by omega) (by omega) hN hΔ (by omega)
  rw [show v+2-1=v+1 by omega] at hb
  have hv5 : 5 ≤ v := by
    by_cases hv4 : v=4
    · rw [hN] at hb
      have he : e = 0 ∨ e = 1 := by omega
      rcases he with he|he
      · rw [show d=3 by omega,he,hv4] at hb
        exact False.elim ((by decide : ¬ _) hb)
      · rw [show d=2 by omega,he,hv4] at hb
        exact False.elim ((by decide : ¬ _) hb)
    · omega
  have hu : v*v ≤ e^3 := (unit_bound hCA hv5).2
  by_cases hv8 : 8 ≤ v
  · have he2 : 2*v ≤ e*e := by
      apply Nat.le_of_not_gt; intro hx
      have hu2 := Nat.mul_self_le_mul_self hu
      have hp := Nat.mul_pos (Nat.mul_pos (by omega : 0<v) (by omega : 0<v)) (by omega : 0<v)
      have h8 := Nat.mul_le_mul_right (v*v*v) hv8
      have lt : e*e*(e*e)*(e*e) < 2*v*(2*v)*(2*v) :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_self_le_mul_self (Nat.le_of_lt hx)))
          (Nat.mul_lt_mul_of_pos_left hx (Nat.mul_pos (by omega) (by omega)))
      grind
    let w := v-5
    have hw : v=w+5 := by unfold w;omega
    have hi := cube_identity (show v=w+4+1 by omega) hd
    dsimp only at hi
    rw [← hN] at hi
    have hs := sharpen_identity (e:=e) hw
    have hp : 0 < surplus w e := by unfold surplus; omega
    have ht := Nat.mul_le_mul_left (20*v^6) he2
    apply Nat.le_of_not_gt; intro hf
    have hc := Nat.mul_le_mul_left (correction (w+4) e) (Nat.le_of_lt hf)
    rw [Nat.mul_add (correction (w+4) e) (e^3+10*v*e),Nat.mul_comm _ (40*v)] at hi
    omega
  · have he : 3 ≤ e := by
      by_cases h : e ≤ 2
      · have hl := Nat.mul_le_mul (Nat.mul_self_le_mul_self h) h
        have hg := Nat.mul_self_le_mul_self hv5
        grind
      · omega
    have ht := Nat.mul_le_mul_left v (show 4*v ≤ 10*e by omega)
    grind

#print axioms cube_bound
#print axioms cubic_limit
#print axioms unit_bound
#print axioms sharp_cube
end CoveringArrayLowerBound
