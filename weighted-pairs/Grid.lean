import WeightedPairs
namespace CoveringArrayLowerBound

/-- An entry (v,j,e) rules out v²+e rows on j columns. -/
def rejects (v j e : Nat) : Bool :=
  let n := v*v+e
  let d := j*(v-1)-(n-1)
  let x := j*e*(v+e)
  decide (1 ≤ v ∧ 2 ≤ j ∧ 2 ≤ d ∧
    j*(j-1)*e*(2*d*n*n+x*n+x*x) < n*(2*d*n+2*x)*(2*d*n+2*x))

theorem by_projection {N k v j e : Nat} {A : Fin N → Fin k → Fin v}
    (hCA : IsCoveringArray N k v A) (hj : j ≤ k) (bad : rejects v j e = true) :
    v*v+e+1 ≤ N := by
  simp only [rejects,decide_eq_true_eq] at bad
  obtain ⟨hv,hk,hd,hbad⟩ := bad
  let n := v*v+e
  let d := j*(v-1)-(n-1)
  have hΔ : d+(n-1)=j*(v-1) := by unfold d n; omega
  apply Nat.lt_of_not_ge
  intro hn
  let emb : Fin j → Fin k := fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hj⟩
  let B : Fin n → Fin j → Fin v := fun r i =>
    if h : r.val < N then A ⟨r.val,h⟩ (emb i) else ⟨0,hv⟩
  have hb : IsCoveringArray n j v B := by
    intro i l hil x y
    have hne : emb i ≠ emb l := by
      intro eq
      exact hil (Fin.ext (congrArg (fun z : Fin k => z.val) eq))
    obtain ⟨r,hx,hy⟩ := hCA (emb i) (emb l) hne x y
    refine ⟨⟨r.val, Nat.lt_of_lt_of_le r.isLt hn⟩, ?_⟩
    simpa [B,r.isLt] using And.intro hx hy
  exact Nat.not_lt_of_le (weighted_pairs B hb hk hv (E:=e) rfl hΔ hd) hbad

def jumps : List (Nat × Nat × Nat) := [
    (3,5,0), (3,6,2), (4,6,1), (4,7,2), (4,8,3), (5,7,2),
    (5,8,3), (5,10,4), (6,8,3), (6,9,4), (6,11,5), (7,9,3),
    (7,10,5), (7,13,6), (8,10,4), (8,11,5), (8,12,6), (8,14,7),
    (9,11,4), (9,12,6), (9,13,7), (9,15,8), (10,12,5), (10,13,7),
    (10,14,8), (10,16,9), (11,13,5), (11,14,7), (11,15,8), (11,16,9),
    (11,17,10), (12,14,6), (12,15,8), (12,16,9), (12,17,10), (12,18,11),
    (13,15,6), (13,16,8), (13,17,10), (13,18,11), (13,20,12), (13,23,13),
    (14,16,6), (14,17,9), (14,18,11), (14,19,12), (14,21,13), (14,23,14),
    (15,17,7), (15,18,10), (15,19,11), (15,20,12), (15,21,13), (15,22,14),
    (15,24,15), (16,18,7), (16,19,10), (16,20,12), (16,21,13), (16,22,14),
    (16,23,15), (16,25,16), (16,30,17), (17,19,7), (17,20,11), (17,21,13),
    (17,22,14), (17,23,15), (17,24,16), (17,26,17), (17,29,18), (18,20,8),
    (18,21,11), (18,22,13), (18,23,15), (18,24,16), (18,25,17), (18,27,18),
    (18,29,19), (19,21,8), (19,22,12), (19,23,14), (19,24,16), (19,25,17),
    (19,26,18), (19,28,19), (19,30,20), (19,36,21), (20,22,8), (20,23,12),
    (20,24,15), (20,25,16), (20,26,18), (20,27,19), (20,29,20), (20,31,21),
    (20,34,22), (21,23,9), (21,24,13), (21,25,15), (21,26,17), (21,27,18),
    (21,28,20), (21,30,21), (21,31,22), (21,34,23), (22,24,9), (22,25,13),
    (22,26,16), (22,27,18), (22,28,19), (22,29,20), (22,30,21), (22,31,22),
    (22,32,23), (22,34,24), (22,39,25), (23,25,9), (23,26,14), (23,27,16),
    (23,28,18), (23,29,20), (23,30,21), (23,31,22), (23,32,23), (23,33,24),
    (23,35,25), (23,38,26), (24,26,10), (24,27,14), (24,28,17), (24,29,19),
    (24,30,21), (24,31,22), (24,32,23), (24,33,24), (24,34,25), (24,36,26),
    (24,38,27), (24,46,28), (25,27,10), (25,28,15), (25,29,18), (25,30,20),
    (25,31,22), (25,32,23), (25,33,24), (25,34,25), (25,35,26), (25,37,27),
    (25,39,28), (25,43,29)]

set_option maxRecDepth 4000 in
theorem grid_ok : jumps.all (fun p => rejects p.1 p.2.1 p.2.2) = true := by decide

theorem grid_lower {N k v j e : Nat} {A : Fin N → Fin k → Fin v}
    (hCA : IsCoveringArray N k v A) (hj : j ≤ k) (h : (v,j,e) ∈ jumps) :
    v*v+e+1 ≤ N := by
  exact by_projection hCA hj (List.all_eq_true.mp grid_ok (v,j,e) h)

theorem at25 {N k : Nat} {A : Fin N → Fin k → Fin 25}
    (hCA : IsCoveringArray N k 25 A) (hk : 43 ≤ k) : 655 ≤ N :=
  by_projection (e:=29) hCA hk (by decide)

theorem at1000 {N : Nat} {A : Fin N → Fin 1002 → Fin 1000}
    (hCA : IsCoveringArray N 1002 1000 A) : 1000144 ≤ N :=
  by_projection (e:=143) hCA (Nat.le_refl _) (by decide)

#print axioms grid_lower
#print axioms at25
#print axioms at1000
end CoveringArrayLowerBound
