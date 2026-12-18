module
@[expose] public section
/-
  CoveringArrayLowerBound.lean
  Unconditional v^(2/3) lower bound for CAN(2, v+2, v) and general polynomial bound
  for strength-2 covering arrays, formalized from first principles in core Lean 4.37.0
  with zero external dependencies and zero custom axioms.

  Main results proved from `IsCoveringArray`:
  1. `t1_poly`: For every CA(v^2 + E; 2, k, v) with k >= 2, v >= 1, E >= 1,
     Delta = k*(v-1) - (v^2 + E - 1) >= 1, P = 2*Delta*(v^2+E) - k*(k-1)*E:
       8 * P^3 <= 27 * Delta * k^3 * (k - 1) * (v + E)^2 * E^3.
  2. `t1_nat`: Sharp single-threshold Nat inequality with the 4*tau bonus.
  3. `can_v_plus_2_ge_v23`: For every v >= 134 and every CA(N; 2, v+2, v),
       v^2 <= N  and  v^2 <= (N - v^2)^3   (i.e. N >= v^2 + ceil(v^(2/3))).
  4. `can_v_plus_2_liminf_four_thirds`: For all a, b with 0 < b and 3*a < 4*b,
       there exists v0 such that for all v >= v0 and every CA(N; 2, v+2, v),
       v^2 <= N  and  a^3 * v^2 <= b^3 * (N - v^2)^3
       (i.e. liminf_{v -> inf} (CAN(2, v+2, v) - v^2) / v^(2/3) >= 4/3).
-/

namespace CoveringArrayLowerBound

/-- Strength-2 covering array: an N x k array on v symbols in which every ordered pair
    of symbols appears in every pair of distinct columns. Repeated rows and arbitrary
    symbol frequencies are allowed. -/
def IsCoveringArray (N k v : Nat) (A : Fin N → Fin k → Fin v) : Prop :=
  ∀ (i j : Fin k), i ≠ j → ∀ (x y : Fin v), ∃ (r : Fin N), A r i = x ∧ A r j = y

/-! ### Finite sums over `Fin n` -/

def finSum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

theorem finSum_zero (f : Fin 0 → Nat) : finSum 0 f = 0 := rfl

theorem finSum_succ (n : Nat) (f : Fin (n + 1) → Nat) :
    finSum (n + 1) f = finSum n (fun i => f i.castSucc) + f (Fin.last n) := rfl

theorem finSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum_succ]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_add (n : Nat) (f g : Fin n → Nat) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum_succ, ih]
    omega

theorem finSum_const (n c : Nat) : finSum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum_succ, ih, Nat.succ_mul]

theorem finSum_mul_left (n c : Nat) (f : Fin n → Nat) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum_succ, ih, Nat.mul_add]

theorem finSum_mul_right (n c : Nat) (f : Fin n → Nat) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum_succ, ih, Nat.add_mul]

theorem finSum_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [finSum_succ]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finSum_swap (m n : Nat) (f : Fin m → Fin n → Nat) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum_zero]
    exact (by rw [finSum_const]; simp : finSum n (fun _ => 0) = 0).symm
  | succ m ih =>
    simp only [finSum_succ, ih]
    rw [← finSum_add]

theorem finSum_ite_eq {n : Nat} (y : Fin n) (f : Fin n → Nat) :
    finSum n (fun x => if x = y then f x else 0) = f y := by
  induction n with
  | zero => exact Fin.elim0 y
  | succ n ih =>
    simp only [finSum_succ]
    by_cases hlast : y = Fin.last n
    · subst hlast
      have hzero : finSum n (fun i : Fin n => if i.castSucc = Fin.last n then f i.castSucc else 0) = 0 := by
        have h1 : ∀ i : Fin n, (if i.castSucc = Fin.last n then f i.castSucc else 0) = 0 := by
          intro i
          have hne : i.castSucc ≠ Fin.last n := by
            intro heq
            have hv : i.val = n := congrArg Fin.val heq
            exact Nat.ne_of_lt i.isLt hv
          simp [hne]
        rw [finSum_congr h1, finSum_const]; simp
      rw [hzero]; simp
    · have hne_val : y.val ≠ n := by
        intro hval
        apply hlast
        exact Fin.ext hval
      have hlt : y.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp y.isLt) hne_val
      let y' : Fin n := ⟨y.val, hlt⟩
      have hy : y = y'.castSucc := Fin.ext rfl
      have hne_last : Fin.last n ≠ y := fun h => hlast h.symm
      simp only [hne_last, ite_false, Nat.add_zero]
      have hstep : ∀ i : Fin n,
          (if i.castSucc = y then f i.castSucc else 0) =
          (if i = y' then f i.castSucc else 0) := by
        intro i
        rw [hy]
        by_cases h : i = y'
        · subst h; simp
        · have h2 : i.castSucc ≠ y'.castSucc := by
            intro he
            apply h
            exact Fin.ext (congrArg (fun z : Fin (n + 1) => z.val) he)
          simp [h, h2]
      rw [finSum_congr hstep, ih y' (fun i => f i.castSucc), ← hy]

theorem finSum_ite_eq_rev {n : Nat} (y : Fin n) (f : Fin n → Nat) :
    finSum n (fun x => if y = x then f x else 0) = f y := by
  have h : ∀ x : Fin n, (if y = x then f x else 0) = (if x = y then f x else 0) := by
    intro x
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : y ≠ x := fun h => hxy h.symm
      simp [hxy, hyx]
  rw [finSum_congr h, finSum_ite_eq]

theorem finSum_ne_add_self {n : Nat} (y : Fin n) (f : Fin n → Nat) :
    finSum n (fun x => if x ≠ y then f x else 0) + f y = finSum n f := by
  have h1 : f y = finSum n (fun x => if x = y then f x else 0) := (finSum_ite_eq y f).symm
  rw [h1, ← finSum_add]
  apply finSum_congr
  intro x
  by_cases hxy : x = y <;> simp [hxy]

theorem finSum_pos_of_exists {n : Nat} {f : Fin n → Nat} (i : Fin n) (hi : 1 ≤ f i) :
    1 ≤ finSum n f := by
  have hsplit := finSum_ne_add_self i f
  omega

theorem finSum_term_le {n : Nat} (f : Fin n → Nat) (i : Fin n) : f i ≤ finSum n f := by
  have hsplit := finSum_ne_add_self i f
  omega

theorem finSum_sq_le_sq_finSum (n : Nat) (f : Fin n → Nat) :
    finSum n (fun i => f i * f i) ≤ finSum n f * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum_succ]
    have hih := ih (fun i => f i.castSucc)
    let S := finSum n (fun i => f i.castSucc)
    let a := f (Fin.last n)
    have hexp : (S + a) * (S + a) = S * S + 2 * S * a + a * a := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have hcomm : a * S = S * a := Nat.mul_comm a S
      have h2 : 2 * S * a = S * a + S * a := by
        rw [Nat.succ_mul, Nat.one_mul, Nat.add_mul]
      omega
    have hih' : finSum n (fun i => f i.castSucc * f i.castSucc) ≤ S * S := hih
    change finSum n (fun i => f i.castSucc * f i.castSucc) + a * a ≤ (S + a) * (S + a)
    rw [hexp]
    exact Nat.add_le_add_right (Nat.le_trans hih' (Nat.le_add_right _ _)) (a * a)

/-! ### Elementary `Nat` arithmetic lemmas -/

theorem nat_le_of_mul_self_le {a b : Nat} (h : a * a ≤ b * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := Nat.lt_of_not_le hab
    have hsq : b * b < a * a := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
    omega

theorem nat_two_mul_le_pred_mul_add_two (a : Nat) : 2 * a ≤ a * (a - 1) + 2 := by
  cases a with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ k =>
      have h1 : (k + 2) * (k + 1) = k * k + 3 * k + 2 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        simp only [Nat.mul_one]
        have h2k : 2 * k = k + k := by rw [Nat.succ_mul, Nat.one_mul]
        have h3k : 3 * k = k + k + k := by rw [Nat.succ_mul, Nat.succ_mul, Nat.one_mul]
        omega
      show 2 * (k + 2) ≤ (k + 2) * (k + 1) + 2
      rw [h1]
      have h0 : 0 ≤ k * k := Nat.zero_le _
      omega

theorem nat_four_mul_sub_le_sq (p q e : Nat) : 4 * p * (q * e - p) ≤ (q * e) * (q * e) := by
  by_cases h : q * e ≤ p
  · have h0 : q * e - p = 0 := Nat.sub_eq_zero_of_le h
    rw [h0]; simp
  · have hlt : p < q * e := Nat.lt_of_not_le h
    let m := q * e - p
    have hqe : q * e = p + m := by omega
    have hpm : 2 * p * m ≤ p * p + m * m := by
      by_cases h1 : p ≤ m
      · let d := m - p
        have hm : m = p + d := by omega
        have he1 : 2 * p * (p + d) = 2 * (p * p) + 2 * (p * d) := by
          rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
        have he2 : (p + d) * (p + d) = p * p + 2 * (p * d) + d * d := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have hc : d * p = p * d := Nat.mul_comm d p
          have h2 : 2 * (p * d) = p * d + p * d := by rw [Nat.succ_mul, Nat.one_mul]
          omega
        rw [hm, he1, he2]
        have hdd : 0 ≤ d * d := Nat.zero_le _
        have hpp : 2 * (p * p) = p * p + p * p := by rw [Nat.succ_mul, Nat.one_mul]
        omega
      · let d := p - m
        have hp : p = m + d := by omega
        have he1 : 2 * (m + d) * m = 2 * (m * m) + 2 * (d * m) := by
          rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
        have he2 : (m + d) * (m + d) = m * m + 2 * (d * m) + d * d := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have hc : m * d = d * m := Nat.mul_comm m d
          have h2 : 2 * (d * m) = d * m + d * m := by rw [Nat.succ_mul, Nat.one_mul]
          omega
        rw [hp, he1, he2]
        have hdd : 0 ≤ d * d := Nat.zero_le _
        have hmm : 2 * (m * m) = m * m + m * m := by rw [Nat.succ_mul, Nat.one_mul]
        omega
    have hexp : (p + m) * (p + m) = p * p + 2 * p * m + m * m := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have hc : m * p = p * m := Nat.mul_comm m p
      have h2 : 2 * p * m = p * m + p * m := by
        rw [Nat.succ_mul, Nat.one_mul, Nat.add_mul]
      omega
    have h4 : 4 * p * m = 2 * p * m + 2 * p * m := by
      have : (4 : Nat) = 2 + 2 := rfl
      rw [this, Nat.add_mul, Nat.add_mul]
    change 4 * p * m ≤ (q * e) * (q * e)
    rw [hqe, hexp]
    omega

theorem nat_cell_min_bound (d p q : Nat) : (1 + d) * min (q * d) p ≤ (q + p) * d := by
  by_cases h : q * d ≤ p
  · rw [Nat.min_eq_left h]
    calc (1 + d) * (q * d) = q * d + d * (q * d) := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ q * d + d * p := Nat.add_le_add_left (Nat.mul_le_mul_left d h) _
      _ = (q + p) * d := by rw [Nat.add_mul, Nat.mul_comm d p]
  · have hle : p ≤ q * d := Nat.le_of_not_le h
    rw [Nat.min_eq_right hle]
    calc (1 + d) * p = p + d * p := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ q * d + d * p := Nat.add_le_add_right hle _
      _ = (q + p) * d := by rw [Nat.add_mul, Nat.mul_comm d p]

theorem nat_sub_min_le_sub (a b c : Nat) (hab : a ≤ b) : a - min a c ≤ b - c := by
  by_cases h : a ≤ c
  · rw [Nat.min_eq_left h]; simp
  · have hle : c ≤ a := Nat.le_of_not_le h
    rw [Nat.min_eq_right hle]
    omega

/-! ### Covering array block counts, cell counts, and double-counting identities -/

section CoveringArrayCounts

variable {N k v : Nat} (A : Fin N → Fin k → Fin v)

def blockSize (i : Fin k) (x : Fin v) : Nat :=
  finSum N (fun r => if A r i = x then 1 else 0)

def cellSize (i j : Fin k) (x y : Fin v) : Nat :=
  finSum N (fun r => if A r i = x ∧ A r j = y then 1 else 0)

def excess (i : Fin k) (x : Fin v) : Nat :=
  blockSize A i x - v

def cellExcess (i j : Fin k) (x y : Fin v) : Nat :=
  cellSize A i j x y - 1

def agree (r s : Fin N) : Nat :=
  finSum k (fun i => if A r i = A s i then 1 else 0)

def rowH (r : Fin N) : Nat :=
  finSum k (fun i => excess A i (A r i))

def rowR (r : Fin N) : Nat :=
  finSum k (fun i => finSum k (fun j => if i ≠ j then cellExcess A i j (A r i) (A r j) else 0))

theorem sum_blockSize (i : Fin k) : finSum v (fun x => blockSize A i x) = N := by
  unfold blockSize
  rw [finSum_swap]
  have h1 : ∀ r : Fin N, finSum v (fun x => if A r i = x then 1 else 0) = 1 :=
    fun r => finSum_ite_eq_rev (A r i) (fun _ => 1)
  rw [finSum_congr h1, finSum_const, Nat.mul_one]

theorem sum_cellSize_y (i j : Fin k) (x : Fin v) :
    finSum v (fun y => cellSize A i j x y) = blockSize A i x := by
  unfold cellSize blockSize
  rw [finSum_swap]
  apply finSum_congr
  intro r
  by_cases hri : A r i = x
  · simp only [hri, true_and, ite_true]
    exact finSum_ite_eq_rev (A r j) (fun _ => 1)
  · simp only [hri, false_and, ite_false]
    rw [finSum_const]; simp

theorem sum_cellSize_x (i j : Fin k) (y : Fin v) :
    finSum v (fun x => cellSize A i j x y) = blockSize A j y := by
  unfold cellSize blockSize
  rw [finSum_swap]
  apply finSum_congr
  intro r
  by_cases hrj : A r j = y
  · simp only [hrj, and_true, ite_true]
    exact finSum_ite_eq_rev (A r i) (fun _ => 1)
  · simp only [hrj, and_false, ite_false]
    rw [finSum_const]; simp

theorem cellSize_ge_one (hCA : IsCoveringArray N k v A) {i j : Fin k} (hij : i ≠ j)
    (x y : Fin v) : 1 ≤ cellSize A i j x y := by
  obtain ⟨r, hri, hrj⟩ := hCA i j hij x y
  unfold cellSize
  apply finSum_pos_of_exists r
  simp [hri, hrj]

theorem cellSize_eq_one_add (hCA : IsCoveringArray N k v A) {i j : Fin k} (hij : i ≠ j)
    (x y : Fin v) : cellSize A i j x y = 1 + cellExcess A i j x y := by
  have h1 := cellSize_ge_one A hCA hij x y
  unfold cellExcess
  omega

theorem exists_other_col (hk : 2 ≤ k) (i : Fin k) : ∃ j : Fin k, i ≠ j := by
  by_cases h0 : i.val = 0
  · refine ⟨⟨1, by omega⟩, ?_⟩
    intro heq
    have hv : i.val = 1 := congrArg Fin.val heq
    omega
  · refine ⟨⟨0, by omega⟩, ?_⟩
    intro heq
    have hv : i.val = 0 := congrArg Fin.val heq
    omega

theorem blockSize_ge_v (hCA : IsCoveringArray N k v A) (hk : 2 ≤ k) (i : Fin k) (x : Fin v) :
    v ≤ blockSize A i x := by
  obtain ⟨j, hij⟩ := exists_other_col hk i
  rw [← sum_cellSize_y A i j x]
  have h1 : finSum v (fun _ => 1) = v := by rw [finSum_const, Nat.mul_one]
  exact Nat.le_trans (Nat.le_of_eq h1.symm) (finSum_le (fun y => cellSize_ge_one A hCA hij x y))

theorem blockSize_eq_v_add (hCA : IsCoveringArray N k v A) (hk : 2 ≤ k) (i : Fin k) (x : Fin v) :
    blockSize A i x = v + excess A i x := by
  have h1 := blockSize_ge_v A hCA hk i x
  unfold excess
  omega

theorem ca_size_ge_v_sq (hCA : IsCoveringArray N k v A) (hk : 2 ≤ k) : v * v ≤ N := by
  let i0 : Fin k := ⟨0, by omega⟩
  rw [← sum_blockSize A i0]
  have h1 : finSum v (fun _ => v) = v * v := finSum_const v v
  exact Nat.le_trans (Nat.le_of_eq h1.symm) (finSum_le (fun x => blockSize_ge_v A hCA hk i0 x))

theorem sum_excess (hCA : IsCoveringArray N k v A) (hk : 2 ≤ k) {E : Nat} (hN : N = v * v + E)
    (i : Fin k) : finSum v (fun x => excess A i x) = E := by
  have hsum : finSum v (fun x => v + excess A i x) = N :=
    Eq.trans (finSum_congr (fun x => (blockSize_eq_v_add A hCA hk i x).symm)) (sum_blockSize A i)
  rw [finSum_add, finSum_const] at hsum
  exact Nat.add_left_cancel (hsum.trans hN)

theorem sum_cellExcess_y (hCA : IsCoveringArray N k v A) (hk : 2 ≤ k) {i j : Fin k} (hij : i ≠ j)
    (x : Fin v) : finSum v (fun y => cellExcess A i j x y) = excess A i x := by
  have h1 : finSum v (fun y => 1 + cellExcess A i j x y) = blockSize A i x :=
    Eq.trans (finSum_congr (fun y => (cellSize_eq_one_add A hCA hij x y).symm)) (sum_cellSize_y A i j x)
  rw [finSum_add, finSum_const, Nat.mul_one, blockSize_eq_v_add A hCA hk i x] at h1
  exact Nat.add_left_cancel h1

theorem sum_cellExcess_x (hCA : IsCoveringArray N k v A) (hk : 2 ≤ k) {i j : Fin k} (hij : i ≠ j)
    (y : Fin v) : finSum v (fun x => cellExcess A i j x y) = excess A j y := by
  have h1 : finSum v (fun x => 1 + cellExcess A i j x y) = blockSize A j y :=
    Eq.trans (finSum_congr (fun x => (cellSize_eq_one_add A hCA hij x y).symm)) (sum_cellSize_x A i j y)
  rw [finSum_add, finSum_const, Nat.mul_one, blockSize_eq_v_add A hCA hk j y] at h1
  exact Nat.add_left_cancel h1

theorem cellExcess_le_left (hCA : IsCoveringArray N k v A) (hk : 2 ≤ k) {i j : Fin k} (hij : i ≠ j)
    (x y : Fin v) : cellExcess A i j x y ≤ excess A i x := by
  rw [← sum_cellExcess_y A hCA hk hij x]
  exact finSum_term_le (fun y' => cellExcess A i j x y') y

theorem cellExcess_le_right (hCA : IsCoveringArray N k v A) (hk : 2 ≤ k) {i j : Fin k} (hij : i ≠ j)
    (x y : Fin v) : cellExcess A i j x y ≤ excess A j y := by
  rw [← sum_cellExcess_x A hCA hk hij y]
  exact finSum_term_le (fun x' => cellExcess A i j x' y) x

theorem sum_cellExcess_xy (hCA : IsCoveringArray N k v A) (hk : 2 ≤ k) {E : Nat} (hN : N = v * v + E)
    {i j : Fin k} (hij : i ≠ j) :
    finSum v (fun x => finSum v (fun y => cellExcess A i j x y)) = E := by
  have h1 : ∀ x, finSum v (fun y => cellExcess A i j x y) = excess A i x :=
    fun x => sum_cellExcess_y A hCA hk hij x
  rw [finSum_congr h1, sum_excess A hCA hk hN i]

/-! ### Per-row agreement identities and inequality -/

theorem sum_agree_ne (hCA : IsCoveringArray N k v A) (hk : 2 ≤ k) (hv : 1 ≤ v) (r : Fin N) :
    finSum N (fun s => if s ≠ r then agree A r s else 0) = k * (v - 1) + rowH A r := by
  have h1 : ∀ s : Fin N,
      (if s ≠ r then agree A r s else 0) =
      finSum k (fun i => if s ≠ r ∧ A r i = A s i then 1 else 0) := by
    intro s
    by_cases hsr : s ≠ r
    · rw [ite_eq_left hsr]
      unfold agree
      apply finSum_congr; intro i
      by_cases ha : A r i = A s i
      · rw [ite_eq_left ha, ite_eq_left ⟨hsr, ha⟩]
      · rw [ite_eq_right ha, ite_eq_right (fun h => ha h.2)]
    · rw [ite_eq_right hsr]
      have h0 : ∀ i : Fin k, (if s ≠ r ∧ A r i = A s i then 1 else 0) = 0 :=
        fun i => ite_eq_right (fun h => hsr h.1)
      rw [finSum_congr h0, finSum_const]; simp
  rw [finSum_congr h1, finSum_swap]
  have hcol : ∀ i : Fin k,
      finSum N (fun s => if s ≠ r ∧ A r i = A s i then 1 else 0) =
      (v - 1) + excess A i (A r i) := by
    intro i
    have hsplit := finSum_ne_add_self r (fun s => if A s i = A r i then 1 else 0)
    have hself : (if A r i = A r i then 1 else 0) = 1 := ite_eq_left rfl
    rw [hself] at hsplit
    have hconv : finSum N (fun s => if s ≠ r ∧ A r i = A s i then 1 else 0) =
                 finSum N (fun s => if s ≠ r then (if A s i = A r i then 1 else 0) else 0) := by
      apply finSum_congr; intro s
      by_cases hsr : s ≠ r
      · rw [ite_eq_left hsr]
        by_cases ha : A s i = A r i
        · rw [ite_eq_left ha, ite_eq_left ⟨hsr, ha.symm⟩]
        · rw [ite_eq_right ha, ite_eq_right (fun h => ha h.2.symm)]
      · rw [ite_eq_right hsr, ite_eq_right (fun h => hsr h.1)]
    rw [hconv]
    have hbs : finSum N (fun s => if A s i = A r i then 1 else 0) = blockSize A i (A r i) := rfl
    rw [hbs, blockSize_eq_v_add A hCA hk i (A r i)] at hsplit
    omega
  rw [finSum_congr hcol, finSum_add, finSum_const]
  rfl

theorem agree_mul_pred (r s : Fin N) :
    agree A r s * (agree A r s - 1) =
    finSum k (fun i => finSum k (fun j =>
      if i ≠ j ∧ A r i = A s i ∧ A r j = A s j then 1 else 0)) := by
  unfold agree
  let f : Fin k → Nat := fun i => if A r i = A s i then 1 else 0
  have hsq : finSum k f * finSum k f =
      finSum k (fun i => finSum k (fun j => f i * f j)) := by
    rw [← finSum_mul_right]
    apply finSum_congr; intro i
    rw [← finSum_mul_left]
  have hdiag : finSum k (fun i => f i * f i) = finSum k f := by
    apply finSum_congr; intro i
    show (if A r i = A s i then 1 else 0) * (if A r i = A s i then 1 else 0) =
         if A r i = A s i then 1 else 0
    by_cases h : A r i = A s i <;> simp [h]
  have hsplit : finSum k (fun i => finSum k (fun j => f i * f j)) =
      finSum k (fun i => finSum k (fun j => if i ≠ j then f i * f j else 0)) +
      finSum k (fun i => f i * f i) := by
    rw [← finSum_add]
    apply finSum_congr; intro i
    have hsp := finSum_ne_add_self i (fun j => f i * f j)
    have hswap : finSum k (fun j => if i ≠ j then f i * f j else 0) =
                 finSum k (fun j => if j ≠ i then f i * f j else 0) := by
      apply finSum_congr; intro j
      by_cases h : i = j
      · subst h; simp
      · have h2 : j ≠ i := fun he => h he.symm
        simp [h, h2]
    rw [hswap]; exact hsp.symm
  have hpred : finSum k f * (finSum k f - 1) + finSum k f = finSum k f * finSum k f := by
    cases finSum k f with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.mul_succ]
  have hiff : finSum k (fun i => finSum k (fun j => if i ≠ j then f i * f j else 0)) =
      finSum k (fun i => finSum k (fun j =>
        if i ≠ j ∧ A r i = A s i ∧ A r j = A s j then 1 else 0)) := by
    apply finSum_congr; intro i
    apply finSum_congr; intro j
    show (if i ≠ j then (if A r i = A s i then 1 else 0) * (if A r j = A s j then 1 else 0) else 0) = _
    by_cases h1 : i ≠ j <;> by_cases h2 : A r i = A s i <;> by_cases h3 : A r j = A s j <;> simp [h1, h2, h3]
  change finSum k f * (finSum k f - 1) = _
  omega

theorem sum_agree_mul_pred_ne (r : Fin N) :
    finSum N (fun s => if s ≠ r then agree A r s * (agree A r s - 1) else 0) = rowR A r := by
  have h1 : ∀ s : Fin N,
      (if s ≠ r then agree A r s * (agree A r s - 1) else 0) =
      finSum k (fun i => finSum k (fun j =>
        if s ≠ r ∧ i ≠ j ∧ A r i = A s i ∧ A r j = A s j then 1 else 0)) := by
    intro s
    by_cases hsr : s ≠ r
    · rw [ite_eq_left hsr, agree_mul_pred A r s]
      apply finSum_congr; intro i
      apply finSum_congr; intro j
      by_cases h : i ≠ j ∧ A r i = A s i ∧ A r j = A s j
      · rw [ite_eq_left h, ite_eq_left ⟨hsr, h⟩]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.2)]
    · rw [ite_eq_right hsr]
      have h0 : ∀ i : Fin k, finSum k (fun j =>
          if s ≠ r ∧ i ≠ j ∧ A r i = A s i ∧ A r j = A s j then 1 else 0) = 0 := by
        intro i
        have hi : ∀ j : Fin k, (if s ≠ r ∧ i ≠ j ∧ A r i = A s i ∧ A r j = A s j then 1 else 0) = 0 :=
          fun j => ite_eq_right (fun h => hsr h.1)
        rw [finSum_congr hi, finSum_const]; simp
      rw [finSum_congr h0, finSum_const]; simp
  rw [finSum_congr h1, finSum_swap]
  unfold rowR
  apply finSum_congr; intro i
  rw [finSum_swap]
  apply finSum_congr; intro j
  by_cases hij : i ≠ j
  · rw [ite_eq_left hij]
    have hsplit := finSum_ne_add_self r (fun s => if A s i = A r i ∧ A s j = A r j then 1 else 0)
    have hself : (if A r i = A r i ∧ A r j = A r j then 1 else 0) = 1 := ite_eq_left ⟨rfl, rfl⟩
    rw [hself] at hsplit
    have hconv : finSum N (fun s => if s ≠ r ∧ i ≠ j ∧ A r i = A s i ∧ A r j = A s j then 1 else 0) =
                 finSum N (fun s => if s ≠ r then (if A s i = A r i ∧ A s j = A r j then 1 else 0) else 0) := by
      apply finSum_congr; intro s
      by_cases hsr : s ≠ r
      · rw [ite_eq_left hsr]
        by_cases h : A s i = A r i ∧ A s j = A r j
        · rw [ite_eq_left h, ite_eq_left ⟨hsr, hij, h.1.symm, h.2.symm⟩]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.2.2.1.symm, h'.2.2.2.symm⟩)]
      · rw [ite_eq_right hsr, ite_eq_right (fun h => hsr h.1)]
    rw [hconv]
    have hcs : finSum N (fun s => if A s i = A r i ∧ A s j = A r j then 1 else 0) =
               cellSize A i j (A r i) (A r j) := rfl
    rw [hcs] at hsplit
    unfold cellExcess
    omega
  · rw [ite_eq_right hij]
    have h0 : ∀ s : Fin N, (if s ≠ r ∧ i ≠ j ∧ A r i = A s i ∧ A r j = A s j then 1 else 0) = 0 :=
      fun s => ite_eq_right (fun h => hij h.2.1)
    rw [finSum_congr h0, finSum_const]; simp

/-- Per-row fundamental agreement inequality: `2 * Δ + 2 * h_r ≤ R_r`. -/
theorem row_agreement_ineq (hCA : IsCoveringArray N k v A) (hk : 2 ≤ k) (hv : 1 ≤ v)
    {Δ : Nat} (hΔ : Δ + (N - 1) = k * (v - 1)) (r : Fin N) :
    2 * Δ + 2 * rowH A r ≤ rowR A r := by
  have hsum : finSum N (fun s => if s ≠ r then 2 * agree A r s else 0) ≤
              finSum N (fun s => if s ≠ r then agree A r s * (agree A r s - 1) + 2 else 0) := by
    apply finSum_le; intro s
    by_cases hsr : s ≠ r
    · simp only [ite_eq_left hsr]
      exact nat_two_mul_le_pred_mul_add_two (agree A r s)
    · simp only [ite_eq_right hsr]; exact Nat.le_refl 0
  have hlhs : finSum N (fun s => if s ≠ r then 2 * agree A r s else 0) =
              2 * finSum N (fun s => if s ≠ r then agree A r s else 0) := by
    rw [← finSum_mul_left]
    apply finSum_congr; intro s
    by_cases hsr : s ≠ r <;> simp [hsr]
  have hrhs : finSum N (fun s => if s ≠ r then agree A r s * (agree A r s - 1) + 2 else 0) =
              finSum N (fun s => if s ≠ r then agree A r s * (agree A r s - 1) else 0) +
              finSum N (fun s => if s ≠ r then 2 else 0) := by
    rw [← finSum_add]
    apply finSum_congr; intro s
    by_cases hsr : s ≠ r <;> simp [hsr]
  have hcnt : finSum N (fun s => if s ≠ r then 2 else 0) = 2 * (N - 1) := by
    have hsp := finSum_ne_add_self r (fun _ => 2)
    rw [finSum_const] at hsp
    have hNpos : 1 ≤ N := Nat.lt_of_le_of_lt (Nat.zero_le r.val) r.isLt
    omega
  rw [hlhs, hrhs, hcnt, sum_agree_ne A hCA hk hv r, sum_agree_mul_pred_ne A r] at hsum
  omega

/-! ### Global sums of `rowH` and truncated cell excesses -/

theorem sum_rowH_le (hCA : IsCoveringArray N k v A) (hk : 2 ≤ k) {E : Nat} (hN : N = v * v + E) :
    finSum N (fun r => rowH A r) ≤ k * E * (v + E) := by
  unfold rowH
  rw [finSum_swap]
  have hcol : ∀ i : Fin k, finSum N (fun r => excess A i (A r i)) ≤ E * (v + E) := by
    intro i
    have hrew : finSum N (fun r => excess A i (A r i)) =
        finSum v (fun x => blockSize A i x * excess A i x) := by
      have h1 : ∀ r : Fin N, excess A i (A r i) =
          finSum v (fun x => if A r i = x then excess A i x else 0) :=
        fun r => (finSum_ite_eq_rev (A r i) (fun x => excess A i x)).symm
      rw [finSum_congr h1, finSum_swap]
      apply finSum_congr; intro x
      unfold blockSize
      rw [← finSum_mul_right]
      apply finSum_congr; intro r
      by_cases h : A r i = x <;> simp [h]
    rw [hrew]
    have h2 : finSum v (fun x => blockSize A i x * excess A i x) =
        v * finSum v (fun x => excess A i x) + finSum v (fun x => excess A i x * excess A i x) := by
      rw [← finSum_mul_left, ← finSum_add]
      apply finSum_congr; intro x
      rw [blockSize_eq_v_add A hCA hk i x, Nat.add_mul]
    rw [h2]
    have hsq := finSum_sq_le_sq_finSum v (fun x => excess A i x)
    rw [sum_excess A hCA hk hN i] at hsq ⊢
    calc v * E + finSum v (fun x => excess A i x * excess A i x)
        ≤ v * E + E * E := Nat.add_le_add_left hsq _
      _ = E * (v + E) := by rw [Nat.mul_add, Nat.mul_comm v E]
  calc finSum k (fun i => finSum N (fun r => excess A i (A r i)))
      ≤ finSum k (fun _ => E * (v + E)) := finSum_le hcol
    _ = k * (E * (v + E)) := finSum_const k _
    _ = k * E * (v + E) := (Nat.mul_assoc k E (v + E)).symm

def rowTrunc (p q : Nat) (r : Fin N) : Nat :=
  finSum k (fun i => finSum k (fun j =>
    if i ≠ j then min (q * cellExcess A i j (A r i) (A r j)) p else 0))

theorem sum_rowTrunc_le (hCA : IsCoveringArray N k v A) (hk : 2 ≤ k) {E : Nat} (hN : N = v * v + E)
    (p q : Nat) :
    finSum N (fun r => rowTrunc A p q r) ≤ k * (k - 1) * (q + p) * E := by
  unfold rowTrunc
  rw [finSum_swap]
  have hcol1 : ∀ i : Fin k,
      finSum N (fun r => finSum k (fun j =>
        if i ≠ j then min (q * cellExcess A i j (A r i) (A r j)) p else 0)) ≤
      (k - 1) * (q + p) * E := by
    intro i
    rw [finSum_swap]
    have hpair : ∀ j : Fin k,
        finSum N (fun r => if i ≠ j then min (q * cellExcess A i j (A r i) (A r j)) p else 0) ≤
        (if i ≠ j then (q + p) * E else 0) := by
      intro j
      by_cases hij : i ≠ j
      · rw [ite_eq_left hij]
        have hrew : finSum N (fun r => min (q * cellExcess A i j (A r i) (A r j)) p) =
            finSum v (fun x => finSum v (fun y =>
              cellSize A i j x y * min (q * cellExcess A i j x y) p)) := by
          have h1 : ∀ r : Fin N, min (q * cellExcess A i j (A r i) (A r j)) p =
              finSum v (fun x => finSum v (fun y =>
                if A r i = x ∧ A r j = y then min (q * cellExcess A i j x y) p else 0)) := by
            intro r
            have hinner : ∀ x : Fin v,
                finSum v (fun y => if A r i = x ∧ A r j = y then min (q * cellExcess A i j x y) p else 0) =
                (if A r i = x then min (q * cellExcess A i j x (A r j)) p else 0) := by
              intro x
              by_cases hx : A r i = x
              · simp only [hx, true_and, ite_true]
                exact finSum_ite_eq_rev (A r j) (fun y => min (q * cellExcess A i j x y) p)
              · simp only [hx, false_and, ite_false]
                rw [finSum_const]; simp
            rw [finSum_congr hinner]
            exact (finSum_ite_eq_rev (A r i) (fun x => min (q * cellExcess A i j x (A r j)) p)).symm
          rw [finSum_congr h1, finSum_swap]
          apply finSum_congr; intro x
          rw [finSum_swap]
          apply finSum_congr; intro y
          unfold cellSize
          rw [← finSum_mul_right]
          apply finSum_congr; intro r
          by_cases h : A r i = x ∧ A r j = y <;> simp [h]
        have hdrop : finSum N (fun r => if i ≠ j then min (q * cellExcess A i j (A r i) (A r j)) p else 0) =
                     finSum N (fun r => min (q * cellExcess A i j (A r i) (A r j)) p) :=
          finSum_congr (fun r => ite_eq_left hij)
        rw [hdrop, hrew]
        have hbd : finSum v (fun x => finSum v (fun y =>
              cellSize A i j x y * min (q * cellExcess A i j x y) p)) ≤
            finSum v (fun x => finSum v (fun y => (q + p) * cellExcess A i j x y)) := by
          apply finSum_le; intro x
          apply finSum_le; intro y
          rw [cellSize_eq_one_add A hCA hij x y]
          exact nat_cell_min_bound (cellExcess A i j x y) p q
        calc finSum v (fun x => finSum v (fun y =>
                cellSize A i j x y * min (q * cellExcess A i j x y) p))
            ≤ finSum v (fun x => finSum v (fun y => (q + p) * cellExcess A i j x y)) := hbd
          _ = (q + p) * finSum v (fun x => finSum v (fun y => cellExcess A i j x y)) := by
              rw [← finSum_mul_left]
              apply finSum_congr; intro x
              rw [finSum_mul_left]
          _ = (q + p) * E := by rw [sum_cellExcess_xy A hCA hk hN hij]
      · rw [ite_eq_right hij]
        have h0 : ∀ r : Fin N, (if i ≠ j then min (q * cellExcess A i j (A r i) (A r j)) p else 0) = 0 :=
          fun r => ite_eq_right hij
        rw [finSum_congr h0, finSum_const]; simp
    have hsumj := finSum_le hpair
    have hcnt : finSum k (fun j => if i ≠ j then (q + p) * E else 0) = (k - 1) * ((q + p) * E) := by
      have hsp := finSum_ne_add_self i (fun _ => (q + p) * E)
      have hsw : finSum k (fun j => if i ≠ j then (q + p) * E else 0) =
                 finSum k (fun j => if j ≠ i then (q + p) * E else 0) := by
        apply finSum_congr; intro j
        by_cases h : i = j
        · subst h; simp
        · have h2 : j ≠ i := fun he => h he.symm
          simp [h, h2]
      rw [finSum_const] at hsp
      rw [hsw]
      have hk' : k = (k - 1) + 1 := by omega
      have hkm : k * ((q + p) * E) = (k - 1) * ((q + p) * E) + (q + p) * E := by
        calc k * ((q + p) * E) = ((k - 1) + 1) * ((q + p) * E) := by rw [← hk']
          _ = (k - 1) * ((q + p) * E) + (q + p) * E := by rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [hcnt, ← Nat.mul_assoc] at hsumj
    exact hsumj
  calc finSum k (fun i => finSum N (fun r => finSum k (fun j =>
          if i ≠ j then min (q * cellExcess A i j (A r i) (A r j)) p else 0)))
      ≤ finSum k (fun _ => (k - 1) * (q + p) * E) := finSum_le hcol1
    _ = k * ((k - 1) * (q + p) * E) := finSum_const k _
    _ = k * (k - 1) * (q + p) * E := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]

/-! ### Core quadratic soft-threshold inequality per row -/

theorem row_soft_threshold_quad (hCA : IsCoveringArray N k v A) (hk : 2 ≤ k) (hv : 1 ≤ v)
    {Δ : Nat} (hΔ : Δ + (N - 1) = k * (v - 1)) (p q : Nat) (r : Fin N) :
    8 * p * q * Δ + 8 * p * q * rowH A r ≤
      4 * p * rowTrunc A p q r + (q * rowH A r) * (q * rowH A r) := by
  have hrow := row_agreement_ineq A hCA hk hv hΔ r
  have hsplitR : q * rowR A r = rowTrunc A p q r +
      finSum k (fun i => finSum k (fun j =>
        if i ≠ j then q * cellExcess A i j (A r i) (A r j) -
                      min (q * cellExcess A i j (A r i) (A r j)) p else 0)) := by
    unfold rowR rowTrunc
    rw [← finSum_mul_left, ← finSum_add]
    apply finSum_congr; intro i
    rw [← finSum_mul_left, ← finSum_add]
    apply finSum_congr; intro j
    by_cases hij : i ≠ j
    · rw [ite_eq_left hij, ite_eq_left hij, ite_eq_left hij]
      have hm : min (q * cellExcess A i j (A r i) (A r j)) p ≤ q * cellExcess A i j (A r i) (A r j) :=
        Nat.min_le_left _ _
      omega
    · rw [ite_eq_right hij, ite_eq_right hij, ite_eq_right hij, Nat.mul_zero]
  have htail : 4 * p * finSum k (fun i => finSum k (fun j =>
        if i ≠ j then q * cellExcess A i j (A r i) (A r j) -
                      min (q * cellExcess A i j (A r i) (A r j)) p else 0)) ≤
      (q * rowH A r) * (q * rowH A r) := by
    have hterm : ∀ i j : Fin k,
        4 * p * (if i ≠ j then q * cellExcess A i j (A r i) (A r j) -
                               min (q * cellExcess A i j (A r i) (A r j)) p else 0) ≤
        (q * excess A i (A r i)) * (q * excess A j (A r j)) := by
      intro i j
      by_cases hij : i ≠ j
      · simp only [ite_eq_left hij]
        let t := q * cellExcess A i j (A r i) (A r j) -
                 min (q * cellExcess A i j (A r i) (A r j)) p
        have htl : t ≤ q * excess A i (A r i) - p :=
          nat_sub_min_le_sub _ _ _ (Nat.mul_le_mul_left q (cellExcess_le_left A hCA hk hij _ _))
        have htr : t ≤ q * excess A j (A r j) - p :=
          nat_sub_min_le_sub _ _ _ (Nat.mul_le_mul_left q (cellExcess_le_right A hCA hk hij _ _))
        have hsq : (4 * p * t) * (4 * p * t) ≤
            ((q * excess A i (A r i)) * (q * excess A j (A r j))) *
            ((q * excess A i (A r i)) * (q * excess A j (A r j))) := by
          have hl := Nat.le_trans (Nat.mul_le_mul_left (4 * p) htl)
            (nat_four_mul_sub_le_sq p q (excess A i (A r i)))
          have hr := Nat.le_trans (Nat.mul_le_mul_left (4 * p) htr)
            (nat_four_mul_sub_le_sq p q (excess A j (A r j)))
          let a := q * excess A i (A r i)
          let b := q * excess A j (A r j)
          have hrearr : (a * a) * (b * b) = (a * b) * (a * b) := by ac_rfl
          exact Nat.le_trans (Nat.mul_le_mul hl hr) (Nat.le_of_eq hrearr)
        exact nat_le_of_mul_self_le hsq
      · simp only [ite_eq_right hij, Nat.mul_zero]; exact Nat.zero_le _
    have hsum2 : finSum k (fun i => finSum k (fun j =>
          (q * excess A i (A r i)) * (q * excess A j (A r j)))) =
        (q * rowH A r) * (q * rowH A r) := by
      unfold rowH
      rw [← finSum_mul_left]
      have h1 : ∀ i : Fin k, finSum k (fun j => (q * excess A i (A r i)) * (q * excess A j (A r j))) =
          (q * excess A i (A r i)) * finSum k (fun j => q * excess A j (A r j)) :=
        fun i => finSum_mul_left k _ _
      rw [finSum_congr h1, finSum_mul_right]
    rw [← hsum2, ← finSum_mul_left]
    apply finSum_le; intro i
    rw [← finSum_mul_left]
    apply finSum_le; intro j
    exact hterm i j
  have hmul : 4 * p * (q * (2 * Δ + 2 * rowH A r)) ≤ 4 * p * (q * rowR A r) :=
    Nat.mul_le_mul_left (4 * p) (Nat.mul_le_mul_left q hrow)
  have hlhs_eq : 4 * p * (q * (2 * Δ + 2 * rowH A r)) =
                 8 * p * q * Δ + 8 * p * q * rowH A r := by
    rw [Nat.mul_add, Nat.mul_add]
    have h8 : ∀ x : Nat, 4 * p * (q * (2 * x)) = 8 * p * q * x := by
      intro x
      have h42 : (4 : Nat) * 2 = 8 := rfl
      rw [← h42]; ac_rfl
    rw [h8 Δ, h8 (rowH A r)]
  rw [hlhs_eq, hsplitR, Nat.mul_add] at hmul
  exact Nat.le_trans hmul (Nat.add_le_add_left htail _)

/-! ### Theorem 1 (`t1_poly`): Pure-`Nat` closed-form polynomial bound -/

theorem t1_poly (hCA : IsCoveringArray N k v A) (hk : 2 ≤ k) (hv : 1 ≤ v)
    {E Δ P : Nat} (hE : 1 ≤ E) (hN : N = v * v + E)
    (hΔ : Δ + (N - 1) = k * (v - 1)) (hΔpos : 1 ≤ Δ)
    (hP : P + k * (k - 1) * E = 2 * Δ * N) :
    8 * P ^ 3 ≤ 27 * Δ * k ^ 3 * (k - 1) * (v + E) ^ 2 * E ^ 3 := by
  let Q := k * (k - 1) * E
  let p := P
  let q := 3 * Q
  let y : Fin N → Nat := fun r => 2 * q * Δ - rowTrunc A p q r
  have hy_sq : ∀ r : Fin N, 4 * p * (y r * y r) ≤ 2 * (q * q * q) * Δ * (rowH A r * rowH A r) := by
    intro r
    have hq := row_soft_threshold_quad A hCA hk hv hΔ p q r
    have hy1 : 4 * p * y r ≤ (q * rowH A r) * (q * rowH A r) := by
      show 4 * p * (2 * q * Δ - rowTrunc A p q r) ≤ _
      by_cases htr : 2 * q * Δ ≤ rowTrunc A p q r
      · rw [Nat.sub_eq_zero_of_le htr]; simp
      · have hmul_sub : 4 * p * (2 * q * Δ - rowTrunc A p q r) + 4 * p * rowTrunc A p q r =
                        8 * p * q * Δ := by
          rw [← Nat.mul_add]
          have hadd : (2 * q * Δ - rowTrunc A p q r) + rowTrunc A p q r = 2 * q * Δ := by omega
          rw [hadd]
          have h42 : (4 : Nat) * 2 = 8 := rfl
          rw [← h42]; ac_rfl
        have hq' : 8 * p * q * Δ ≤ 4 * p * rowTrunc A p q r + (q * rowH A r) * (q * rowH A r) :=
          Nat.le_trans (Nat.le_add_right _ _) hq
        rw [← hmul_sub, Nat.add_comm (4 * p * rowTrunc A p q r)] at hq'
        exact Nat.le_of_add_le_add_right hq'
    have hy_le : y r ≤ 2 * q * Δ := Nat.sub_le _ _
    let h := rowH A r
    have hrearr : ((q * h) * (q * h)) * (2 * q * Δ) = 2 * (q * q * q) * Δ * (h * h) := by
      have hqh : (q * h) * (q * h) = q * q * (h * h) := by
        calc (q * h) * (q * h) = q * (h * (q * h)) := Nat.mul_assoc _ _ _
          _ = q * (q * (h * h)) := by rw [Nat.mul_left_comm h q h]
          _ = q * q * (h * h) := (Nat.mul_assoc q q (h * h)).symm
      rw [hqh, Nat.mul_comm]
      calc (2 * q * Δ) * (q * q * (h * h))
          = (2 * q * Δ * (q * q)) * (h * h) := (Nat.mul_assoc _ _ _).symm
        _ = (2 * q * (q * q) * Δ) * (h * h) := by rw [Nat.mul_right_comm (2 * q) Δ (q * q)]
        _ = 2 * (q * q * q) * Δ * (h * h) := by rw [Nat.mul_assoc 2 q (q * q), Nat.mul_assoc q q q]
    calc 4 * p * (y r * y r)
        = (4 * p * y r) * y r := (Nat.mul_assoc (4 * p) (y r) (y r)).symm
      _ ≤ ((q * h) * (q * h)) * (2 * q * Δ) := Nat.mul_le_mul hy1 hy_le
      _ = 2 * (q * q * q) * Δ * (h * h) := hrearr
  have hy_pair : ∀ r s : Fin N,
      4 * p * (y r * y s) ≤ 2 * (q * q * q) * Δ * (rowH A r * rowH A s) := by
    intro r s
    apply nat_le_of_mul_self_le
    let C := 2 * (q * q * q) * Δ
    have hr := hy_sq r
    have hs := hy_sq s
    have hmul_sq : ∀ a u w : Nat, (a * (u * w)) * (a * (u * w)) = (a * (u * u)) * (a * (w * w)) := by
      intro a u w
      have huw : (u * w) * (u * w) = (u * u) * (w * w) := by
        rw [Nat.mul_assoc u w _, Nat.mul_left_comm w u w, ← Nat.mul_assoc u u _]
      calc (a * (u * w)) * (a * (u * w))
          = (a * a) * ((u * w) * (u * w)) := by
            rw [Nat.mul_assoc a (u * w) _, Nat.mul_left_comm (u * w) a (u * w), ← Nat.mul_assoc a a _]
        _ = (a * a) * ((u * u) * (w * w)) := by rw [huw]
        _ = (a * (u * u)) * (a * (w * w)) := by
            rw [Nat.mul_assoc a (u * u) _, Nat.mul_left_comm (u * u) a (w * w), ← Nat.mul_assoc a a _]
    rw [hmul_sq (4 * p) (y r) (y s), hmul_sq C (rowH A r) (rowH A s)]
    exact Nat.mul_le_mul hr hs
  have hsum_sq : 4 * p * (finSum N y * finSum N y) ≤
                 2 * (q * q * q) * Δ * (finSum N (fun r => rowH A r) * finSum N (fun r => rowH A r)) := by
    have hl : 4 * p * (finSum N y * finSum N y) =
              finSum N (fun r => finSum N (fun s => 4 * p * (y r * y s))) := by
      rw [← finSum_mul_right, ← finSum_mul_left]
      apply finSum_congr; intro r
      rw [← finSum_mul_left, ← finSum_mul_left]
    have hr : 2 * (q * q * q) * Δ * (finSum N (fun r => rowH A r) * finSum N (fun r => rowH A r)) =
              finSum N (fun r => finSum N (fun s => 2 * (q * q * q) * Δ * (rowH A r * rowH A s))) := by
      rw [← finSum_mul_right, ← finSum_mul_left]
      apply finSum_congr; intro r
      rw [← finSum_mul_left, ← finSum_mul_left]
    rw [hl, hr]
    exact finSum_le (fun r => finSum_le (fun s => hy_pair r s))
  have hsum_y_ge : 2 * P * Q ≤ finSum N y := by
    have hadd : 2 * q * Δ * N ≤ finSum N y + finSum N (fun r => rowTrunc A p q r) := by
      rw [← finSum_add]
      have hconst : 2 * q * Δ * N = finSum N (fun _ => 2 * q * Δ) := by
        rw [finSum_const, Nat.mul_comm]
      rw [hconst]
      apply finSum_le; intro r
      show 2 * q * Δ ≤ (2 * q * Δ - rowTrunc A p q r) + rowTrunc A p q r
      omega
    have htr := sum_rowTrunc_le A hCA hk hN p q
    have htr' : finSum N (fun r => rowTrunc A p q r) ≤ (q + p) * Q := by
      calc finSum N (fun r => rowTrunc A p q r)
          ≤ k * (k - 1) * (q + p) * E := htr
        _ = (q + p) * (k * (k - 1) * E) := by
            rw [Nat.mul_right_comm (k * (k - 1)) (q + p) E, Nat.mul_comm (k * (k - 1) * E) (q + p)]
    have h2qΔN : 2 * q * Δ * N = 3 * Q * (P + Q) := by
      calc 2 * (3 * Q) * Δ * N = 3 * Q * (2 * Δ * N) := by
            rw [Nat.mul_comm 2 (3 * Q), Nat.mul_assoc (3 * Q) 2 Δ, Nat.mul_assoc (3 * Q) (2 * Δ) N]
        _ = 3 * Q * (P + Q) := by rw [← hP]
    have hqpQ : (q + p) * Q = 3 * Q * Q + P * Q := by
      show (3 * Q + P) * Q = _
      rw [Nat.add_mul]
    have h3Q : 3 * Q * (P + Q) = 3 * Q * Q + P * Q + 2 * P * Q := by
      rw [Nat.mul_add]
      have hcomm : 3 * Q * P = 3 * (P * Q) := by
        rw [Nat.mul_assoc, Nat.mul_comm Q P]
      have h2PQ : 2 * P * Q = 2 * (P * Q) := Nat.mul_assoc 2 P Q
      omega
    omega
  have hH := sum_rowH_le A hCA hk hN
  have hmain : 4 * P * ((2 * P * Q) * (2 * P * Q)) ≤
               2 * ((3 * Q) * (3 * Q) * (3 * Q)) * Δ * ((k * E * (v + E)) * (k * E * (v + E))) := by
    calc 4 * P * ((2 * P * Q) * (2 * P * Q))
        ≤ 4 * P * (finSum N y * finSum N y) :=
          Nat.mul_le_mul_left (4 * P) (Nat.mul_le_mul hsum_y_ge hsum_y_ge)
      _ ≤ 2 * ((3 * Q) * (3 * Q) * (3 * Q)) * Δ *
          (finSum N (fun r => rowH A r) * finSum N (fun r => rowH A r)) := hsum_sq
      _ ≤ 2 * ((3 * Q) * (3 * Q) * (3 * Q)) * Δ * ((k * E * (v + E)) * (k * E * (v + E))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hH hH)
  have hQpos : 0 < Q := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have h2Q2pos : 0 < 2 * (Q * Q) := Nat.mul_pos (by omega) (Nat.mul_pos hQpos hQpos)
  have hlhs_fac : 4 * P * ((2 * P * Q) * (2 * P * Q)) = (2 * (Q * Q)) * (8 * P ^ 3) := by
    have hp3 : P ^ 3 = P * P * P := by simp [Nat.pow_succ]
    rw [hp3]
    have h1 : (2 * P * Q) * (2 * P * Q) = 4 * (P * P) * (Q * Q) := by
      have h2p : (2 * P) * (2 * P) = 4 * (P * P) := by
        rw [Nat.mul_assoc 2 P _, Nat.mul_left_comm P 2 P, ← Nat.mul_assoc 2 2 _]
      calc (2 * P * Q) * (2 * P * Q)
          = (2 * P) * (Q * ((2 * P) * Q)) := Nat.mul_assoc _ _ _
        _ = (2 * P) * ((2 * P) * (Q * Q)) := by rw [Nat.mul_left_comm Q (2 * P) Q]
        _ = ((2 * P) * (2 * P)) * (Q * Q) := (Nat.mul_assoc _ _ _).symm
        _ = (4 * (P * P)) * (Q * Q) := by rw [h2p]
    rw [h1]
    have h16 : (4 : Nat) * 4 = 2 * 8 := rfl
    calc 4 * P * (4 * (P * P) * (Q * Q))
        = (4 * 4) * (P * (P * P)) * (Q * Q) := by
          rw [← Nat.mul_assoc (4 * P) _ (Q * Q), Nat.mul_assoc 4 P _,
              Nat.mul_left_comm P 4 (P * P), ← Nat.mul_assoc 4 4 _]
      _ = (2 * (Q * Q)) * (8 * (P * P * P)) := by
          rw [h16, ← Nat.mul_assoc P P P, Nat.mul_assoc (2 * 8) _ (Q * Q),
              Nat.mul_comm (P * P * P) (Q * Q), ← Nat.mul_assoc (2 * 8) (Q * Q) _,
              Nat.mul_assoc 2 8 (Q * Q), Nat.mul_comm 8 (Q * Q), ← Nat.mul_assoc 2 (Q * Q) 8,
              Nat.mul_assoc (2 * (Q * Q)) 8 _]
  have hrhs_fac : 2 * ((3 * Q) * (3 * Q) * (3 * Q)) * Δ * ((k * E * (v + E)) * (k * E * (v + E))) =
                  (2 * (Q * Q)) * (27 * Δ * k ^ 3 * (k - 1) * (v + E) ^ 2 * E ^ 3) := by
    have h3Q : (3 * Q) * (3 * Q) * (3 * Q) = 27 * (Q * Q) * Q := by
      have h9 : (3 * Q) * (3 * Q) = 9 * (Q * Q) := by
        rw [Nat.mul_assoc 3 Q _, Nat.mul_left_comm Q 3 Q, ← Nat.mul_assoc 3 3 _]
      rw [h9, Nat.mul_assoc 9 (Q * Q) _, Nat.mul_left_comm (Q * Q) 3 Q,
          ← Nat.mul_assoc 9 3 _, ← Nat.mul_assoc 27 (Q * Q) Q]
    rw [h3Q]
    have hk3 : k ^ 3 = k * k * k := by simp [Nat.pow_succ]
    have hve2 : (v + E) ^ 2 = (v + E) * (v + E) := by simp [Nat.pow_succ]
    have he3 : E ^ 3 = E * E * E := by simp [Nat.pow_succ]
    rw [hk3, hve2, he3]
    have hL1 : 2 * (27 * (Q * Q) * Q) * Δ * ((k * E * (v + E)) * (k * E * (v + E))) =
               (2 * (Q * Q)) * (27 * Δ * (Q * ((k * E * (v + E)) * (k * E * (v + E))))) := by
      have h1 : 2 * (27 * (Q * Q) * Q) = (2 * (Q * Q)) * (27 * Q) := by
        rw [Nat.mul_right_comm 27 (Q * Q) Q, Nat.mul_left_comm 2 (27 * Q) (Q * Q),
            Nat.mul_comm (27 * Q) (2 * (Q * Q))]
      rw [h1, Nat.mul_assoc (2 * (Q * Q)) (27 * Q) Δ,
          Nat.mul_assoc (2 * (Q * Q)) (27 * Q * Δ) _,
          Nat.mul_assoc 27 Q Δ, Nat.mul_comm Q Δ, ← Nat.mul_assoc 27 Δ Q,
          Nat.mul_assoc (27 * Δ) Q _]
    rw [hL1]
    congr 1
    let s := v + E
    let m := k - 1
    have hinner : (k * m * E) * ((k * E * s) * (k * E * s)) =
                  (k * k * k) * m * (s * s) * (E * E * E) := by ac_rfl
    change 27 * Δ * ((k * m * E) * ((k * E * s) * (k * E * s))) =
           27 * Δ * (k * k * k) * m * (s * s) * (E * E * E)
    rw [hinner]; ac_rfl
  rw [hlhs_fac, hrhs_fac] at hmain
  exact Nat.le_of_mul_le_mul_left hmain h2Q2pos

/-! ### Theorem 1' (`t1_nat`): Sharp finite-`v` `Nat` inequality with the `4*τ` bonus -/

theorem t1_nat (hCA : IsCoveringArray N k v A) (hk : 2 ≤ k) (hv : 1 ≤ v)
    {E Δ : Nat} (hN : N = v * v + E)
    (hΔ : Δ + (N - 1) = k * (v - 1)) (hΔpos : 1 ≤ Δ)
    {τ c : Nat} (hτ : 1 ≤ τ) (hc : c * c ≤ 8 * τ * (Δ + 2 * τ)) :
    (4 * τ + c) * (2 * Δ * N) ≤
      2 * Δ * (k * E * (v + E)) + (4 * τ + c) * (k * (k - 1) * (1 + τ) * E) := by
  have hrow_lin : ∀ r : Fin N,
      (4 * τ + c) * (2 * Δ) ≤ 2 * Δ * rowH A r + (4 * τ + c) * rowTrunc A τ 1 r := by
    intro r
    by_cases hA : 2 * Δ ≤ rowTrunc A τ 1 r
    · calc (4 * τ + c) * (2 * Δ) ≤ (4 * τ + c) * rowTrunc A τ 1 r :=
            Nat.mul_le_mul_left _ hA
        _ ≤ 2 * Δ * rowH A r + (4 * τ + c) * rowTrunc A τ 1 r := Nat.le_add_left _ _
    · have hAlt : rowTrunc A τ 1 r < 2 * Δ := Nat.lt_of_not_le hA
      let y := 2 * Δ - rowTrunc A τ 1 r
      have hy_pos : 1 ≤ y := by omega
      have hy_le : y ≤ 2 * Δ := by omega
      have h2Δ : 2 * Δ = y + rowTrunc A τ 1 r := by omega
      have hq := row_soft_threshold_quad A hCA hk hv hΔ τ 1 r
      simp only [Nat.mul_one, Nat.one_mul] at hq
      have hq2 : 4 * τ * y + 8 * τ * rowH A r ≤ rowH A r * rowH A r := by
        have hy_mul : 4 * τ * y + 4 * τ * rowTrunc A τ 1 r = 8 * τ * Δ := by
          rw [← Nat.mul_add, ← h2Δ]
          calc 4 * τ * (2 * Δ) = 4 * (τ * (2 * Δ)) := Nat.mul_assoc _ _ _
            _ = 4 * (2 * (τ * Δ)) := by rw [Nat.mul_left_comm τ 2 Δ]
            _ = 8 * τ * Δ := by rw [← Nat.mul_assoc 4 2 _, ← Nat.mul_assoc 8 τ Δ]
        omega
      have hh_gt : 4 * τ ≤ rowH A r := by
        by_cases hle : rowH A r ≤ 8 * τ
        · have hsq : rowH A r * rowH A r ≤ 8 * τ * rowH A r :=
            Nat.mul_le_mul_right (rowH A r) hle
          have hpos : 0 < 4 * τ * y := Nat.mul_pos (by omega) hy_pos
          omega
        · omega
      let m := rowH A r - 4 * τ
      have hh_eq : rowH A r = 4 * τ + m := by omega
      have hm_sq : 4 * τ * y + 16 * τ * τ ≤ m * m := by
        rw [hh_eq] at hq2
        have hexp : (4 * τ + m) * (4 * τ + m) = 16 * τ * τ + 8 * τ * m + m * m := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have h16 : (4 * τ) * (4 * τ) = 16 * τ * τ := by
            rw [Nat.mul_assoc 4 τ _, Nat.mul_left_comm τ 4 τ, ← Nat.mul_assoc 4 4 _, ← Nat.mul_assoc]
          have h8 : 4 * τ * m + m * (4 * τ) = 8 * τ * m := by
            rw [Nat.mul_comm m (4 * τ), ← Nat.add_mul, ← Nat.add_mul]
          rw [h16]; omega
        have h8e : 8 * τ * (4 * τ + m) = 32 * τ * τ + 8 * τ * m := by
          rw [Nat.mul_add]
          have h32 : 8 * τ * (4 * τ) = 32 * τ * τ := by
            rw [Nat.mul_assoc 8 τ _, Nat.mul_left_comm τ 4 τ, ← Nat.mul_assoc 8 4 _, ← Nat.mul_assoc]
          rw [h32]
        rw [hexp, h8e] at hq2
        have h32eq : 32 * τ * τ = 16 * τ * τ + 16 * τ * τ := by
          have : (32 : Nat) = 16 + 16 := rfl
          rw [this, Nat.add_mul, Nat.add_mul]
        rw [h32eq] at hq2
        omega
      have hcy : c * y ≤ 2 * Δ * m := by
        apply nat_le_of_mul_self_le
        have hy2a : y * y ≤ 2 * Δ * y := Nat.mul_le_mul_right y hy_le
        have hy2b : y * y ≤ (2 * Δ) * (2 * Δ) := Nat.mul_le_mul hy_le hy_le
        have hstep1 : (c * y) * (c * y) ≤ 8 * τ * (Δ + 2 * τ) * (y * y) := by
          have hcy2 : (c * y) * (c * y) = (c * c) * (y * y) := by ac_rfl
          rw [hcy2]
          exact Nat.mul_le_mul_right (y * y) hc
        have hstep2 : 8 * τ * (Δ + 2 * τ) * (y * y) ≤
                      (4 * Δ * Δ) * (4 * τ * y + 16 * τ * τ) := by
          rw [Nat.mul_add, Nat.add_mul]
          have ht1 : 8 * τ * Δ * (y * y) ≤ (4 * Δ * Δ) * (4 * τ * y) := by
            calc 8 * τ * Δ * (y * y) ≤ 8 * τ * Δ * (2 * Δ * y) := Nat.mul_le_mul_left _ hy2a
              _ = (4 * Δ * Δ) * (4 * τ * y) := by
                have h16 : (8 : Nat) * 2 = 4 * 4 := rfl
                calc 8 * τ * Δ * (2 * Δ * y) = (8 * 2) * (Δ * Δ * τ * y) := by ac_rfl
                  _ = (4 * 4) * (Δ * Δ * τ * y) := by rw [h16]
                  _ = (4 * Δ * Δ) * (4 * τ * y) := by ac_rfl
          have ht2 : 8 * τ * (2 * τ) * (y * y) ≤ (4 * Δ * Δ) * (16 * τ * τ) := by
            calc 8 * τ * (2 * τ) * (y * y)
                ≤ 8 * τ * (2 * τ) * ((2 * Δ) * (2 * Δ)) := Nat.mul_le_mul_left _ hy2b
              _ = (4 * Δ * Δ) * (16 * τ * τ) := by
                have h16t : (8 : Nat) * 2 = 16 := rfl
                have h4d : (2 : Nat) * 2 = 4 := rfl
                calc 8 * τ * (2 * τ) * ((2 * Δ) * (2 * Δ))
                    = (2 * 2) * (8 * 2) * (Δ * Δ * τ * τ) := by ac_rfl
                  _ = 4 * 16 * (Δ * Δ * τ * τ) := by rw [h4d, h16t]
                  _ = (4 * Δ * Δ) * (16 * τ * τ) := by ac_rfl
          rw [Nat.mul_add]
          exact Nat.add_le_add ht1 ht2
        have hstep3 : (4 * Δ * Δ) * (4 * τ * y + 16 * τ * τ) ≤ (2 * Δ * m) * (2 * Δ * m) := by
          have h4d : (2 * Δ * m) * (2 * Δ * m) = (4 * Δ * Δ) * (m * m) := by
            have h4 : (2 : Nat) * 2 = 4 := rfl
            calc (2 * Δ * m) * (2 * Δ * m) = (2 * 2) * (Δ * Δ * m * m) := by ac_rfl
              _ = 4 * (Δ * Δ * m * m) := by rw [h4]
              _ = (4 * Δ * Δ) * (m * m) := by ac_rfl
          rw [h4d]
          exact Nat.mul_le_mul_left _ hm_sq
        exact Nat.le_trans hstep1 (Nat.le_trans hstep2 hstep3)
      have h4ty : 4 * τ * y ≤ 2 * Δ * (4 * τ) := by
        rw [Nat.mul_comm (2 * Δ) (4 * τ)]
        exact Nat.mul_le_mul_left (4 * τ) hy_le
      have hsum : (4 * τ + c) * y ≤ 2 * Δ * rowH A r := by
        rw [hh_eq, Nat.add_mul, Nat.mul_add]
        exact Nat.add_le_add h4ty hcy
      calc (4 * τ + c) * (2 * Δ)
          = (4 * τ + c) * y + (4 * τ + c) * rowTrunc A τ 1 r := by rw [h2Δ, Nat.mul_add]
        _ ≤ 2 * Δ * rowH A r + (4 * τ + c) * rowTrunc A τ 1 r := Nat.add_le_add_right hsum _
  have htot := finSum_le hrow_lin
  rw [finSum_const, finSum_add, finSum_mul_left, finSum_mul_left] at htot
  have hlhs_eq : N * ((4 * τ + c) * (2 * Δ)) = (4 * τ + c) * (2 * Δ * N) := by
    rw [Nat.mul_comm N _, Nat.mul_assoc (4 * τ + c) (2 * Δ) N]
  rw [hlhs_eq] at htot
  have hH := sum_rowH_le A hCA hk hN
  have hT := sum_rowTrunc_le A hCA hk hN τ 1
  exact Nat.le_trans htot (Nat.add_le_add (Nat.mul_le_mul_left _ hH) (Nat.mul_le_mul_left _ hT))

end CoveringArrayCounts

/-! ### Corollaries for `k = v + 2` -/

/-- Helper: every CA(N; 2, v+2, v) with `v >= 2` has `N >= v^2 + 1`. -/
theorem ca_v_plus_2_E_pos {N v : Nat} {A : Fin N → Fin (v + 2) → Fin v}
    (hCA : IsCoveringArray N (v + 2) v A) (hv : 2 ≤ v) : v * v + 1 ≤ N := by
  have hk : 2 ≤ v + 2 := by omega
  have hv1 : 1 ≤ v := by omega
  have hNge : v * v ≤ N := ca_size_ge_v_sq A hCA hk
  by_cases hEq : N = v * v
  · exfalso
    have hN : N = v * v + 0 := by omega
    have hNpos : 0 < N := by rw [hEq]; exact Nat.mul_pos (by omega) (by omega)
    let r0 : Fin N := ⟨0, hNpos⟩
    have hΔ0 : (v - 1) + (N - 1) = (v + 2) * (v - 1) := by
      rw [hEq]
      have hv' : (v - 1) + 1 = v := by omega
      have hmul : (v + 2) * (v - 1) + (v + 2) = (v + 2) * v := by
        calc (v + 2) * (v - 1) + (v + 2) = (v + 2) * ((v - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = (v + 2) * v := by rw [hv']
      have hmul2 : (v + 2) * v = v * v + 2 * v := by rw [Nat.add_mul]
      have hvvpos : 1 ≤ v * v := Nat.mul_pos (by omega) (by omega)
      omega
    have hrow := row_agreement_ineq A hCA hk hv1 hΔ0 r0
    have hR0 : rowR A r0 = 0 := by
      unfold rowR
      have h0 : ∀ i j : Fin (v + 2),
          (if i ≠ j then cellExcess A i j (A r0 i) (A r0 j) else 0) = 0 := by
        intro i j
        by_cases hij : i ≠ j
        · rw [ite_eq_left hij]
          have hle := cellExcess_le_left A hCA hk hij (A r0 i) (A r0 j)
          have hsum := sum_excess A hCA hk hN i
          have hex := finSum_term_le (fun x => excess A i x) (A r0 i)
          omega
        · rw [ite_eq_right hij]
      have hinner : ∀ i : Fin (v + 2),
          finSum (v + 2) (fun j => if i ≠ j then cellExcess A i j (A r0 i) (A r0 j) else 0) = 0 := by
        intro i; rw [finSum_congr (fun j => h0 i j), finSum_const]; simp
      rw [finSum_congr hinner, finSum_const]; simp
    omega
  · omega

/-- For every `v >= 512` and every `CA(N; 2, v+2, v)`, `E^3 >= v^2` (via `t1_poly`). -/
theorem can_v_plus_2_ge_v23_large {N v : Nat} {A : Fin N → Fin (v + 2) → Fin v}
    (hCA : IsCoveringArray N (v + 2) v A) (hv : 512 ≤ v) :
    v * v ≤ N ∧ v * v ≤ (N - v * v) ^ 3 := by
  have hk : 2 ≤ v + 2 := by omega
  have hv1 : 1 ≤ v := by omega
  have hNpos1 := ca_v_plus_2_E_pos hCA (by omega)
  refine ⟨by omega, ?_⟩
  let E := N - v * v
  have hN : N = v * v + E := by omega
  have hEpos : 1 ≤ E := by omega
  by_cases hE3 : v * v ≤ E ^ 3
  · exact hE3
  · exfalso
    have hE3lt : E ^ 3 < v * v := Nat.lt_of_not_le hE3
    have h8E : 8 * E < v := by
      by_cases h : 8 * E < v
      · exact h
      · have hge : v ≤ 8 * E := Nat.le_of_not_lt h
        have hcube : v * v * v ≤ (8 * E) * (8 * E) * (8 * E) :=
          Nat.mul_le_mul (Nat.mul_le_mul hge hge) hge
        have h512 : (8 * E) * (8 * E) * (8 * E) = 512 * (E ^ 3) := by
          have he3 : E ^ 3 = E * E * E := by simp [Nat.pow_succ]
          have h888 : (8 : Nat) * 8 * 8 = 512 := rfl
          rw [he3, ← h888]; ac_rfl
        rw [h512] at hcube
        have hv512 : 512 * (v * v) ≤ v * v * v := by
          calc 512 * (v * v) = (v * v) * 512 := Nat.mul_comm _ _
            _ ≤ (v * v) * v := Nat.mul_le_mul_left _ hv
        have : 512 * (v * v) ≤ 512 * (E ^ 3) := Nat.le_trans hv512 hcube
        have : v * v ≤ E ^ 3 := Nat.le_of_mul_le_mul_left this (by omega)
        omega
    let Δ := v - 1 - E
    have hΔpos : 1 ≤ Δ := by omega
    have hΔ : Δ + (N - 1) = (v + 2) * (v - 1) := by
      have hv' : (v - 1) + 1 = v := by omega
      have h1 : (v + 2) * (v - 1) + (v + 2) = (v + 2) * v := by
        calc (v + 2) * (v - 1) + (v + 2) = (v + 2) * ((v - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = (v + 2) * v := by rw [hv']
      have h2 : (v + 2) * v = v * v + 2 * v := by rw [Nat.add_mul]
      omega
    let v3 := v * v * v
    -- Show 8 * v3 + 5 * ((v+2)*(v+1)*E) <= 5 * (2 * Δ * N)
    have hP_ge : 8 * v3 + 5 * ((v + 2) * (v + 1) * E) ≤ 5 * (2 * Δ * N) := by
      have h1 : Δ + (1 + E) = v := by omega
      have hLHS1 : 10 * Δ * (v * v) + 10 * (1 + E) * (v * v) = 10 * v3 := by
        rw [← Nat.add_mul, ← Nat.mul_add, h1]; dsimp only [v3]; ac_rfl
      have hLHS2 : 10 * Δ * (v * v) ≤ 5 * (2 * Δ * N) := by
        have h10 : (5 : Nat) * 2 = 10 := rfl
        calc 10 * Δ * (v * v) = 5 * (2 * Δ * (v * v)) := by rw [← h10]; ac_rfl
          _ ≤ 5 * (2 * Δ * (v * v + E)) := Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left (2 * Δ) (Nat.le_add_right _ _))
          _ = 5 * (2 * Δ * N) := by rw [← hN]
      have h10e : 10 * (1 + E) * (v * v) = 10 * (v * v) + 10 * (v * v * E) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
        have : 10 * E * (v * v) = 10 * (v * v * E) := by ac_rfl
        rw [this]
      have h5Q : 5 * ((v + 2) * (v + 1) * E) = 5 * (v * v * E) + 15 * (v * E) + 10 * E := by
        have h12 : (v + 2) * (v + 1) = v * v + 3 * v + 2 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; simp only [Nat.mul_one]; omega
        rw [h12, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have h15 : 5 * (3 * v * E) = 15 * (v * E) := by
          have : (5 : Nat) * 3 = 15 := rfl
          rw [← this]; ac_rfl
        have h10 : 5 * (2 * E) = 10 * E := by
          have : (5 : Nat) * 2 = 10 := rfl
          rw [← this]; ac_rfl
        rw [h15, h10]
      have hsmall8 : 8 * (15 * (v * v * E) + 10 * (v * v) + 15 * (v * E) + 10 * E) ≤ 8 * (2 * v3) := by
        have ha : 8 * (15 * (v * v * E)) ≤ 15 * v3 := by
          calc 8 * (15 * (v * v * E)) = 15 * ((v * v) * (8 * E)) := by ac_rfl
            _ ≤ 15 * ((v * v) * v) := Nat.mul_le_mul_left 15 (Nat.mul_le_mul_left (v * v) (Nat.le_of_lt h8E))
            _ = 15 * v3 := rfl
        have hb : 8 * (15 * (v * E)) ≤ 15 * (v * v) := by
          calc 8 * (15 * (v * E)) = 15 * (v * (8 * E)) := by ac_rfl
            _ ≤ 15 * (v * v) := Nat.mul_le_mul_left 15 (Nat.mul_le_mul_left v (Nat.le_of_lt h8E))
        have hc : 8 * (10 * E) ≤ 10 * v := by
          calc 8 * (10 * E) = 10 * (8 * E) := by ac_rfl
            _ ≤ 10 * v := Nat.mul_le_mul_left 10 (Nat.le_of_lt h8E)
        have hv10 : 10 * v ≤ v * v := Nat.mul_le_mul_right v (by omega)
        have hvv : 105 * (v * v) ≤ v3 := by
          calc 105 * (v * v) = (v * v) * 105 := Nat.mul_comm _ _
            _ ≤ (v * v) * v := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have h80 : 8 * (10 * (v * v)) = 80 * (v * v) := by
          have : (8 : Nat) * 10 = 80 := rfl
          rw [← this]; ac_rfl
        have h16 : 8 * (2 * v3) = 16 * v3 := by
          have : (8 : Nat) * 2 = 16 := rfl
          rw [← this]; ac_rfl
        omega
      have hsmall : 15 * (v * v * E) + 10 * (v * v) + 15 * (v * E) + 10 * E ≤ 2 * v3 :=
        Nat.le_of_mul_le_mul_left hsmall8 (by omega)
      rw [h10e] at hLHS1
      rw [h5Q]
      omega
    let P := 2 * Δ * N - (v + 2) * (v + 1) * E
    have hQle : (v + 2) * (v + 1) * E ≤ 2 * Δ * N := by
      have h5le : 5 * ((v + 2) * (v + 1) * E) ≤ 5 * (2 * Δ * N) :=
        Nat.le_trans (Nat.le_add_left _ _) hP_ge
      exact Nat.le_of_mul_le_mul_left h5le (by omega)
    have hPdef : P + (v + 2) * (v + 2 - 1) * E = 2 * Δ * N := by
      show (2 * Δ * N - (v + 2) * (v + 1) * E) + (v + 2) * (v + 1) * E = 2 * Δ * N
      exact Nat.sub_add_cancel hQle
    have h5P : 8 * v3 ≤ 5 * P := by
      have h1 : 5 * P + 5 * ((v + 2) * (v + 1) * E) = 5 * (2 * Δ * N) := by
        rw [← Nat.mul_add]; exact congrArg (5 * ·) hPdef
      omega
    have hpoly := t1_poly A hCA hk hv1 hEpos hN hΔ hΔpos hPdef
    let v9 := v3 * v3 * v3
    have hLHS_lb : 4096 * v9 ≤ 125 * (8 * P ^ 3) := by
      have h53 : (5 * P) ^ 3 = 125 * P ^ 3 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        have h125 : (5 : Nat) * 5 * 5 = 125 := rfl
        rw [← h125]; ac_rfl
      have h83 : (8 * v3) ^ 3 = 512 * v9 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        have h512 : (8 : Nat) * 8 * 8 = 512 := rfl
        show (8 * v3) * (8 * v3) * (8 * v3) = 512 * (v3 * v3 * v3)
        rw [← h512]; ac_rfl
      have hcube : (8 * v3) ^ 3 ≤ (5 * P) ^ 3 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        exact Nat.mul_le_mul (Nat.mul_le_mul h5P h5P) h5P
      rw [h83, h53] at hcube
      have h4096 : (8 : Nat) * 512 = 4096 := rfl
      calc 4096 * v9 = 8 * (512 * v9) := by rw [← h4096, Nat.mul_assoc]
        _ ≤ 8 * (125 * P ^ 3) := Nat.mul_le_mul_left 8 hcube
        _ = 125 * (8 * P ^ 3) := Nat.mul_left_comm 8 125 _
    have hΔve : 8 * (Δ * (v + E) ^ 2) ≤ 9 * v3 := by
      have h1 : Δ * (v + E) ≤ v * v := by
        have hvE : (v - E) + E = v := by omega
        let u := v - E
        have hsq : u * (v + E) + E * E = v * v := by
          have hv_eq : v = u + E := hvE.symm
          have h1' : u * (u + E + E) + E * E = (u + E) * (u + E) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add]
            have hc : E * u = u * E := Nat.mul_comm E u
            omega
          rw [hv_eq]; exact h1'
        have hΔle2 : Δ ≤ u := by omega
        have hle1 : Δ * (v + E) ≤ u * (v + E) := Nat.mul_le_mul_right _ hΔle2
        exact Nat.le_trans hle1 (Nat.le_trans (Nat.le_add_right _ (E * E)) (Nat.le_of_eq hsq))
      have h2 : Δ * (v + E) ^ 2 ≤ (v * v) * (v + E) := by
        have hp2 : (v + E) ^ 2 = (v + E) * (v + E) := by simp [Nat.pow_succ]
        rw [hp2, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right (v + E) h1
      have h3 : 8 * (v + E) ≤ 9 * v := by omega
      calc 8 * (Δ * (v + E) ^ 2)
          ≤ 8 * ((v * v) * (v + E)) := Nat.mul_le_mul_left 8 h2
        _ = (v * v) * (8 * (v + E)) := Nat.mul_left_comm 8 (v * v) (v + E)
        _ ≤ (v * v) * (9 * v) := Nat.mul_le_mul_left (v * v) h3
        _ = 9 * v3 := by dsimp only [v3]; ac_rfl
    have hk4_ub : 64 * ((v + 2) ^ 3 * (v + 1)) ≤ 65 * (v * v * v * v) := by
      have hpoly4 : (v + 2) ^ 3 * (v + 1) ≤ (v + 8) * v3 := by
        have hsq : (v + 2) * (v + 2) = v * v + 4 * v + 4 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have hc : 2 * v = v * 2 := Nat.mul_comm 2 v
          omega
        have hcb : (v + 2) ^ 3 = v3 + 6 * (v * v) + 12 * v + 8 := by
          have hp : (v + 2) ^ 3 = (v + 2) * ((v + 2) * (v + 2)) := by
            simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
          rw [hp, hsq, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
          have t1 : v * (4 * v) = 4 * (v * v) := by ac_rfl
          have t2 : v * (v * v) = v3 := by dsimp only [v3]; ac_rfl
          rw [t1, t2]; omega
        rw [hcb, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.add_mul]
        have t1 : 6 * (v * v) * v = 6 * v3 := by dsimp only [v3]; ac_rfl
        have t2 : 12 * v * v = 12 * (v * v) := by ac_rfl
        have htail : 18 * (v * v) + 20 * v + 8 ≤ v3 := by
          have hv2 : 20 * v + 8 ≤ 2 * (v * v) := by
            have : 21 * v ≤ v * v := Nat.mul_le_mul_right v (by omega)
            omega
          have hv3 : 20 * (v * v) ≤ v3 := by
            calc 20 * (v * v) = (v * v) * 20 := Nat.mul_comm _ _
              _ ≤ (v * v) * v := Nat.mul_le_mul_left _ (by omega)
          omega
        have hr : (v + 8) * v3 = v3 * v + 8 * v3 := by
          rw [Nat.add_mul, Nat.mul_comm v v3]
        rw [t1, t2, hr]
        omega
      have h64v : 64 * (v + 8) ≤ 65 * v := by omega
      calc 64 * ((v + 2) ^ 3 * (v + 1))
          ≤ 64 * ((v + 8) * v3) := Nat.mul_le_mul_left 64 hpoly4
        _ = (64 * (v + 8)) * v3 := (Nat.mul_assoc 64 (v + 8) v3).symm
        _ ≤ (65 * v) * v3 := Nat.mul_le_mul_right v3 h64v
        _ = 65 * (v * v * v * v) := by dsimp only [v3]; ac_rfl
    have hRHS_ub : 512 * (27 * Δ * (v + 2) ^ 3 * (v + 1) * (v + E) ^ 2 * E ^ 3) ≤
                   15795 * v9 := by
      have hre : 27 * Δ * (v + 2) ^ 3 * (v + 1) * (v + E) ^ 2 * E ^ 3 =
                 27 * (Δ * (v + E) ^ 2) * ((v + 2) ^ 3 * (v + 1)) * E ^ 3 := by ac_rfl
      rw [hre]
      have hE3le : E ^ 3 ≤ v * v := Nat.le_of_lt hE3lt
      have h512m : 512 * (27 * (Δ * (v + E) ^ 2) * ((v + 2) ^ 3 * (v + 1)) * E ^ 3) =
                   27 * (8 * (Δ * (v + E) ^ 2)) * (64 * ((v + 2) ^ 3 * (v + 1))) * E ^ 3 := by
        have h8x : (8 : Nat) * 64 = 512 := rfl
        rw [← h8x]; ac_rfl
      rw [h512m]
      have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 27 hΔve) hk4_ub) hE3le
      have hv9_eq : v3 * (v * v * v * v) * (v * v) = v9 := by
        have h1 : (v * v * v * v) * (v * v) = v3 * v3 := by
          dsimp only [v3]; ac_rfl
        calc v3 * (v * v * v * v) * (v * v) = v3 * ((v * v * v * v) * (v * v)) := Nat.mul_assoc _ _ _
          _ = v3 * (v3 * v3) := by rw [h1]
          _ = v3 * v3 * v3 := (Nat.mul_assoc v3 v3 v3).symm
      have hnum : (27 : Nat) * 9 * 65 = 15795 := by decide
      have hrhs_eq : 27 * (9 * v3) * (65 * (v * v * v * v)) * (v * v) = 15795 * v9 := by
        calc 27 * (9 * v3) * (65 * (v * v * v * v)) * (v * v)
            = (27 * 9 * 65) * (v3 * (v * v * v * v) * (v * v)) := by ac_rfl
          _ = 15795 * v9 := by rw [hnum, hv9_eq]
      rw [hrhs_eq] at hprod
      exact hprod
    have hcontra : (512 * 4096) * v9 ≤ (125 * 15795) * v9 := by
      calc (512 * 4096) * v9
          = 512 * (4096 * v9) := Nat.mul_assoc _ _ _
        _ ≤ 512 * (125 * (8 * P ^ 3)) := Nat.mul_le_mul_left 512 hLHS_lb
        _ = 125 * (512 * (8 * P ^ 3)) := Nat.mul_left_comm 512 125 _
        _ ≤ 125 * (512 * (27 * Δ * (v + 2) ^ 3 * (v + 1) * (v + E) ^ 2 * E ^ 3)) :=
            Nat.mul_le_mul_left 125 (Nat.mul_le_mul_left 512 hpoly)
        _ ≤ 125 * (15795 * v9) := Nat.mul_le_mul_left 125 hRHS_ub
        _ = (125 * 15795) * v9 := (Nat.mul_assoc _ _ _).symm
    have hv3pos : 0 < v3 := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hv9pos : 0 < v9 := Nat.mul_pos (Nat.mul_pos hv3pos hv3pos) hv3pos
    rw [Nat.mul_comm (512 * 4096) v9, Nat.mul_comm (125 * 15795) v9] at hcontra
    have hnum_contra : 512 * 4096 ≤ 125 * 15795 := Nat.le_of_mul_le_mul_left hcontra hv9pos
    have hnot : ¬ (512 * 4096 ≤ 125 * 15795) := by decide
    exact hnot hnum_contra

/-! ### Finite range `134 <= v <= 511` via monotonicity + kernel-checked witness tables -/

theorem lt_of_cube_lt_cube {a b : Nat} (h : a * a * a < b * b * b) : a < b := by
  by_cases hab : a < b
  · exact hab
  · have hge : b ≤ a := Nat.le_of_not_lt hab
    have hcb : b * b * b ≤ a * a * a := Nat.mul_le_mul (Nat.mul_le_mul hge hge) hge
    omega

/-- Single boolean check for one `(v, em, tau, c)` witness: verifies `v^2 <= (em+1)^3`,
    `tau`, `c`, the monotonicity side condition, and strict violation of `t1_nat` at `em`. -/
def checkEntry (v em tau c : Nat) : Bool :=
  let dMin := v - 1 - em
  let k := v + 2
  decide (1 ≤ em) &&
  decide (em + 1 < v) &&
  decide (v * v ≤ (em + 1) * (em + 1) * (em + 1)) &&
  decide (1 ≤ tau) &&
  decide (c * c ≤ 8 * tau * (dMin + 2 * tau)) &&
  decide (v + 2 * em + 3 * em * em ≤ v * v) &&
  decide (2 * dMin * (k * em * (v + em)) + (4 * tau + c) * (k * (k - 1) * (1 + tau) * em) <
          (4 * tau + c) * (2 * dMin * (v * v + em)))

def checkList : Nat → List (Nat × Nat × Nat) → Bool
  | _, [] => true
  | v, (em, tau, c) :: rest => checkEntry v em tau c && checkList (v + 1) rest

theorem checkList_sound : ∀ (start : Nat) (xs : List (Nat × Nat × Nat)) (v : Nat),
    checkList start xs = true → start ≤ v → v < start + xs.length →
    ∃ em tau c, checkEntry v em tau c = true := by
  intro start xs
  induction xs generalizing start with
  | nil => intro v _ h1 h2; simp at h2; omega
  | cons hd tl ih =>
    rcases hd with ⟨em, tau, c⟩
    intro v h h1 h2
    unfold checkList at h
    have hboth : checkEntry start em tau c = true ∧ checkList (start + 1) tl = true := by
      cases hc : checkEntry start em tau c <;> simp [hc] at h
      exact ⟨rfl, h⟩
    by_cases heq : v = start
    · subst heq; exact ⟨em, tau, c, hboth.1⟩
    · simp only [List.length_cons] at h2
      exact ih (start + 1) v hboth.2 (by omega) (by omega)

def cert_134_181 : List (Nat × Nat × Nat) :=
  [(26,3,52), (26,3,52), (26,3,52), (26,3,52), (26,3,52), (26,3,53), (26,3,53), (27,3,53), (27,3,53), (27,3,53), (27,3,54), (27,3,54), (27,3,54), (27,3,54), (27,3,54), (28,3,54), (28,3,55), (28,3,55), (28,3,55), (28,3,55), (28,3,56), (28,3,56), (28,3,56), (29,3,56), (29,3,56), (29,3,56), (29,3,57), (29,3,57), (29,3,57), (29,3,57), (29,3,57), (30,3,57), (30,3,58), (30,3,58), (30,3,58), (30,3,58), (30,3,58), (30,3,59), (30,3,59), (31,3,59), (31,3,59), (31,3,59), (31,3,60), (31,3,60), (31,3,60), (31,3,60), (31,3,60), (31,3,60)]
def cert_182_229 : List (Nat × Nat × Nat) :=
  [(32,3,60), (32,3,61), (32,3,61), (32,3,61), (32,3,61), (32,3,61), (32,3,62), (32,3,62), (33,3,62), (33,3,62), (33,3,62), (33,3,62), (33,3,63), (33,3,63), (33,3,63), (33,3,63), (33,4,74), (34,3,63), (34,3,64), (34,3,64), (34,3,64), (34,3,64), (34,4,75), (34,4,75), (34,4,75), (34,4,75), (35,3,65), (35,3,65), (35,4,76), (35,4,76), (35,4,76), (35,4,76), (35,4,77), (35,4,77), (35,4,77), (36,4,77), (36,4,77), (36,4,77), (36,4,78), (36,4,78), (36,4,78), (36,4,78), (36,4,78), (36,4,79), (37,4,79), (37,4,79), (37,4,79), (37,4,79)]
def cert_230_277 : List (Nat × Nat × Nat) :=
  [(37,4,80), (37,4,80), (37,4,80), (37,4,80), (37,4,80), (38,4,80), (38,4,80), (38,4,81), (38,4,81), (38,4,81), (38,4,81), (38,4,81), (38,4,82), (38,4,82), (39,4,82), (39,4,82), (39,4,82), (39,4,82), (39,4,83), (39,4,83), (39,4,83), (39,4,83), (39,4,83), (40,4,83), (40,4,84), (40,4,84), (40,4,84), (40,4,84), (40,4,84), (40,4,85), (40,4,85), (40,4,85), (40,4,85), (41,4,85), (41,4,85), (41,4,85), (41,4,86), (41,4,86), (41,4,86), (41,4,86), (41,4,86), (41,4,87), (41,4,87), (42,4,87), (42,4,87), (42,4,87), (42,4,87), (42,4,88)]
def cert_278_325 : List (Nat × Nat × Nat) :=
  [(42,4,88), (42,4,88), (42,4,88), (42,4,88), (43,4,88), (43,4,88), (43,4,89), (43,4,89), (43,4,89), (43,4,89), (43,4,89), (43,4,89), (43,4,90), (43,4,90), (44,4,90), (44,4,90), (44,4,90), (44,4,90), (44,4,91), (44,4,91), (44,4,91), (44,4,91), (44,4,91), (44,4,91), (45,4,91), (45,4,92), (45,4,92), (45,4,92), (45,4,92), (45,4,92), (45,4,92), (45,4,93), (45,4,93), (45,4,93), (46,4,93), (46,4,93), (46,4,93), (46,4,93), (46,4,94), (46,4,94), (46,4,94), (46,4,94), (46,4,94), (46,4,94), (46,4,95), (47,4,95), (47,4,95), (47,4,95)]
def cert_326_373 : List (Nat × Nat × Nat) :=
  [(47,4,95), (47,4,95), (47,4,96), (47,4,96), (47,4,96), (47,4,96), (47,4,96), (48,4,96), (48,4,96), (48,4,96), (48,4,97), (48,4,97), (48,4,97), (48,4,97), (48,4,97), (48,4,97), (48,4,98), (48,4,98), (49,4,98), (49,4,98), (49,4,98), (49,4,98), (49,4,98), (49,4,99), (49,4,99), (49,4,99), (49,4,99), (49,4,99), (50,4,99), (50,4,99), (50,4,100), (50,4,100), (50,4,100), (50,4,100), (50,4,100), (50,4,100), (50,4,101), (50,4,101), (50,4,101), (51,4,101), (51,4,101), (51,4,101), (51,4,101), (51,4,101), (51,4,102), (51,4,102), (51,4,102), (51,4,102)]
def cert_374_421 : List (Nat × Nat × Nat) :=
  [(51,4,102), (52,4,102), (52,4,102), (52,4,103), (52,4,103), (52,4,103), (52,4,103), (52,4,103), (52,4,103), (52,4,104), (52,4,104), (52,4,104), (53,4,104), (53,4,104), (53,4,104), (53,4,104), (53,4,104), (53,4,105), (53,4,105), (53,4,105), (53,4,105), (53,4,105), (53,4,105), (54,4,105), (54,4,105), (54,4,106), (54,4,106), (54,4,106), (54,4,106), (54,4,106), (54,4,106), (54,5,120), (54,5,120), (54,5,120), (55,4,107), (55,4,107), (55,4,107), (55,4,107), (55,4,107), (55,5,121), (55,5,121), (55,5,121), (55,5,121), (55,5,121), (55,5,121), (55,5,122), (56,5,122), (56,5,122)]
def cert_422_469 : List (Nat × Nat × Nat) :=
  [(56,5,122), (56,5,122), (56,5,122), (56,5,122), (56,5,123), (56,5,123), (56,5,123), (56,5,123), (56,5,123), (57,5,123), (57,5,123), (57,5,124), (57,5,124), (57,5,124), (57,5,124), (57,5,124), (57,5,124), (57,5,125), (57,5,125), (57,5,125), (58,5,125), (58,5,125), (58,5,125), (58,5,125), (58,5,126), (58,5,126), (58,5,126), (58,5,126), (58,5,126), (58,5,126), (58,5,126), (58,5,127), (59,5,127), (59,5,127), (59,5,127), (59,5,127), (59,5,127), (59,5,127), (59,5,128), (59,5,128), (59,5,128), (59,5,128), (59,5,128), (60,5,128), (60,5,128), (60,5,128), (60,5,129), (60,5,129)]
def cert_470_511 : List (Nat × Nat × Nat) :=
  [(60,5,129), (60,5,129), (60,5,129), (60,5,129), (60,5,130), (60,5,130), (60,5,130), (61,5,130), (61,5,130), (61,5,130), (61,5,130), (61,5,130), (61,5,131), (61,5,131), (61,5,131), (61,5,131), (61,5,131), (61,5,131), (61,5,132), (62,5,132), (62,5,132), (62,5,132), (62,5,132), (62,5,132), (62,5,132), (62,5,132), (62,5,133), (62,5,133), (62,5,133), (62,5,133), (62,5,133), (63,5,133), (63,5,133), (63,5,134), (63,5,134), (63,5,134), (63,5,134), (63,5,134), (63,5,134), (63,5,134), (63,5,135), (63,5,135)]

theorem hcert_134_181 : checkList 134 cert_134_181 = true := by decide
theorem hcert_182_229 : checkList 182 cert_182_229 = true := by decide
theorem hcert_230_277 : checkList 230 cert_230_277 = true := by decide
theorem hcert_278_325 : checkList 278 cert_278_325 = true := by decide
theorem hcert_326_373 : checkList 326 cert_326_373 = true := by decide
theorem hcert_374_421 : checkList 374 cert_374_421 = true := by decide
theorem hcert_422_469 : checkList 422 cert_422_469 = true := by decide
theorem hcert_470_511 : checkList 470 cert_470_511 = true := by decide

theorem check_134_511 (v : Nat) (h1 : 134 ≤ v) (h2 : v < 512) :
    ∃ em tau c, checkEntry v em tau c = true := by
  by_cases c1 : v < 182
  · exact checkList_sound 134 cert_134_181 v hcert_134_181 h1 (by change v < 134 + 48; omega)
  by_cases c2 : v < 230
  · exact checkList_sound 182 cert_182_229 v hcert_182_229 (by omega) (by change v < 182 + 48; omega)
  by_cases c3 : v < 278
  · exact checkList_sound 230 cert_230_277 v hcert_230_277 (by omega) (by change v < 230 + 48; omega)
  by_cases c4 : v < 326
  · exact checkList_sound 278 cert_278_325 v hcert_278_325 (by omega) (by change v < 278 + 48; omega)
  by_cases c5 : v < 374
  · exact checkList_sound 326 cert_326_373 v hcert_326_373 (by omega) (by change v < 326 + 48; omega)
  by_cases c6 : v < 422
  · exact checkList_sound 374 cert_374_421 v hcert_374_421 (by omega) (by change v < 374 + 48; omega)
  by_cases c7 : v < 470
  · exact checkList_sound 422 cert_422_469 v hcert_422_469 (by omega) (by change v < 422 + 48; omega)
  · exact checkList_sound 470 cert_470_511 v hcert_470_511 (by omega) (by change v < 470 + 42; omega)

/-- Monotonicity Lemma 1: for `E <= em < v`, `(v - 1 - em)*(v^2 + em) <= (v - 1 - E)*(v^2 + E)`. -/
theorem mono_delta_N {v E em : Nat} (hv : 1 ≤ v) (hE : E ≤ em) (hem : em + 1 ≤ v) :
    (v - 1 - em) * (v * v + em) ≤ (v - 1 - E) * (v * v + E) := by
  let d := em - E
  have hem_eq : em = E + d := by omega
  let Δm := v - 1 - em
  have hΔ_eq : v - 1 - E = Δm + d := by omega
  show Δm * (v * v + em) ≤ (v - 1 - E) * (v * v + E)
  rw [hΔ_eq, hem_eq]
  have hΔle : Δm ≤ v * v := by
    have hvle : v ≤ v * v := Nat.le_mul_of_pos_left v hv
    omega
  have h1 : Δm * (v * v + (E + d)) = Δm * (v * v + E) + Δm * d := by
    rw [← Nat.add_assoc (v * v) E d, Nat.mul_add]
  have h2 : (Δm + d) * (v * v + E) = Δm * (v * v + E) + d * (v * v + E) := Nat.add_mul _ _ _
  have h3 : Δm * d ≤ d * (v * v + E) := by
    rw [Nat.mul_comm Δm d]
    exact Nat.mul_le_mul_left d (Nat.le_trans hΔle (Nat.le_add_right _ _))
  rw [h1, h2]
  exact Nat.add_le_add_left h3 _

/-- Monotonicity Lemma 2: if `v + 2*em + 3*em^2 <= v^2`, then for `E <= em`,
    `(v - 1 - E)*(v + E)*E <= (v - 1 - em)*(v + em)*em`. -/
theorem mono_delta_vE {v E em : Nat} (hE : E ≤ em) (hem : em + 1 ≤ v)
    (hcond : v + 2 * em + 3 * em * em ≤ v * v) :
    (v - 1 - E) * (v + E) * E ≤ (v - 1 - em) * (v + em) * em := by
  have hid : ∀ x, x + 1 ≤ v → (v - 1 - x) * (v + x) * x + (v * x + x * x + x * x * x) = v * v * x := by
    intro x hx
    let u := v - 1 - x
    have hv2 : v = u + (1 + x) := by omega
    have hmul : u * (v + x) + (v + x + x * x) = v * v := by
      have h1 : u * (u + (1 + x) + x) + (u + (1 + x) + x + x * x) = (u + (1 + x)) * (u + (1 + x)) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        have c1 : x * u = u * x := Nat.mul_comm x u
        omega
      rw [hv2]; exact h1
    have hmulx := congrArg (· * x) hmul
    simp only [Nat.add_mul] at hmulx
    exact hmulx
  have h1 := hid E (by omega)
  have h2 := hid em hem
  let d := em - E
  have hem_eq : em = E + d := by omega
  have hdiff : v * em + em * em + em * em * em ≤ (v * E + E * E + E * E * E) + v * v * d := by
    have hv_d : v * em = v * E + v * d := by rw [hem_eq, Nat.mul_add]
    have hsq_d : em * em = E * E + d * (em + E) := by
      rw [hem_eq, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have hc : d * E = E * d := Nat.mul_comm d E
      omega
    have hcb_d : em * em * em = E * E * E + d * (em * em + em * E + E * E) := by
      calc em * em * em = (E + d) * (em * em) := by rw [← hem_eq, Nat.mul_comm (em * em) em]
        _ = E * (em * em) + d * (em * em) := Nat.add_mul _ _ _
        _ = E * (E * E + d * (em + E)) + d * (em * em) := by rw [hsq_d]
        _ = E * (E * E) + E * (d * (em + E)) + d * (em * em) := by rw [Nat.mul_add]
        _ = E * E * E + d * (em * em + em * E + E * E) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_assoc E E E]
            have ha : E * (d * em) = d * (em * E) := by ac_rfl
            have hb : E * (d * E) = d * (E * E) := by ac_rfl
            rw [ha, hb]; omega
    have hsum_bd : v + (em + E) + (em * em + em * E + E * E) ≤ v * v := by
      have h1' : em + E ≤ 2 * em := by omega
      have h2' : em * E ≤ em * em := Nat.mul_le_mul_left em hE
      have h3' : E * E ≤ em * em := Nat.mul_le_mul hE hE
      have h3m : 3 * em * em = em * em + em * em + em * em := by
        rw [Nat.succ_mul, Nat.succ_mul, Nat.one_mul, Nat.add_mul, Nat.add_mul]
      omega
    have hd_bd : v * d + d * (em + E) + d * (em * em + em * E + E * E) ≤ v * v * d := by
      have hl : v * d + d * (em + E) + d * (em * em + em * E + E * E) =
                (v + (em + E) + (em * em + em * E + E * E)) * d := by
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm d (em + E), Nat.mul_comm d (em * em + em * E + E * E)]
      rw [hl]
      exact Nat.mul_le_mul_right d hsum_bd
    have hpart1 : v * em + em * em = (v * E + v * d) + (E * E + d * (em + E)) := by
      rw [hv_d, hsq_d]
    rw [hpart1, hcb_d]
    omega
  have hv2_eq : v * v * em = v * v * E + v * v * d := by rw [hem_eq, Nat.mul_add]
  omega

/-- Corollary 1A: For EVERY `v >= 134` and EVERY `CA(N; 2, v+2, v)`, `v^2 <= N` and `v^2 <= (N - v^2)^3`. -/
theorem can_v_plus_2_ge_v23 {N v : Nat} {A : Fin N → Fin (v + 2) → Fin v}
    (hCA : IsCoveringArray N (v + 2) v A) (hv : 134 ≤ v) :
    v * v ≤ N ∧ v * v ≤ (N - v * v) ^ 3 := by
  by_cases h512 : 512 ≤ v
  · exact can_v_plus_2_ge_v23_large hCA h512
  · have hlt512 : v < 512 := Nat.lt_of_not_le h512
    have hNpos1 := ca_v_plus_2_E_pos hCA (by omega)
    refine ⟨by omega, ?_⟩
    let E := N - v * v
    have hN : N = v * v + E := by omega
    by_cases hE3 : v * v ≤ E ^ 3
    · exact hE3
    · exfalso
      have hE3lt : E * E * E < v * v := by
        have hpow : E ^ 3 = E * E * E := by simp [Nat.pow_succ]
        rw [← hpow]; exact Nat.lt_of_not_le hE3
      rcases check_134_511 v hv hlt512 with ⟨em, tau, c, hchk⟩
      unfold checkEntry at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨⟨hem1, hemv⟩, hem_ub⟩, htau1⟩, hc_sq⟩, hmono_cond⟩, hstrict⟩
      have hE_lt : E < em + 1 := lt_of_cube_lt_cube (Nat.lt_of_lt_of_le hE3lt hem_ub)
      have hE_le : E ≤ em := by omega
      let dMin := v - 1 - em
      let Δ := v - 1 - E
      have hΔpos : 1 ≤ Δ := by omega
      have hΔ : Δ + (N - 1) = (v + 2) * (v - 1) := by
        have hv' : (v - 1) + 1 = v := by omega
        have h1 : (v + 2) * (v - 1) + (v + 2) = (v + 2) * v := by
          calc (v + 2) * (v - 1) + (v + 2) = (v + 2) * ((v - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ = (v + 2) * v := by rw [hv']
        have h2 : (v + 2) * v = v * v + 2 * v := by rw [Nat.add_mul]
        omega
      have hc_le : c * c ≤ 8 * tau * (Δ + 2 * tau) := by
        have hdle : dMin ≤ Δ := by omega
        exact Nat.le_trans hc_sq (Nat.mul_le_mul_left (8 * tau) (Nat.add_le_add_right hdle _))
      have ht1 := t1_nat A hCA (by omega) (by omega) hN hΔ hΔpos htau1 hc_le
      have hm1 : dMin * (v * v + em) ≤ Δ * N := by
        rw [hN]; exact mono_delta_N (by omega) hE_le (by omega)
      have hm2 : Δ * (v + E) * E ≤ dMin * (v + em) * em :=
        mono_delta_vE hE_le (by omega) hmono_cond
      have hLHS_le : (4 * tau + c) * (2 * dMin * (v * v + em)) ≤ (4 * tau + c) * (2 * Δ * N) := by
        apply Nat.mul_le_mul_left
        rw [Nat.mul_assoc 2 dMin _, Nat.mul_assoc 2 Δ N]
        exact Nat.mul_le_mul_left 2 hm1
      have hRHS1_le : 2 * Δ * ((v + 2) * E * (v + E)) ≤ 2 * dMin * ((v + 2) * em * (v + em)) := by
        have hl : 2 * Δ * ((v + 2) * E * (v + E)) = 2 * (v + 2) * (Δ * (v + E) * E) := by ac_rfl
        have hr : 2 * dMin * ((v + 2) * em * (v + em)) = 2 * (v + 2) * (dMin * (v + em) * em) := by ac_rfl
        rw [hl, hr]
        exact Nat.mul_le_mul_left _ hm2
      have hRHS2_le : (4 * tau + c) * ((v + 2) * (v + 2 - 1) * (1 + tau) * E) ≤
                      (4 * tau + c) * ((v + 2) * (v + 2 - 1) * (1 + tau) * em) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hE_le)
      have hcomb := Nat.le_trans hLHS_le (Nat.le_trans ht1 (Nat.add_le_add hRHS1_le hRHS2_le))
      exact Nat.not_le_of_lt hstrict hcomb

/-! ### Asymptotic `4/3` bound (`liminf E / v^(2/3) >= 4/3`) directly from `t1_poly` -/

/-- Helper for `can_v_plus_2_liminf_four_thirds` with opaque `K >= 2048*b^3 + 100`. -/
theorem can_v_plus_2_liminf_aux (a b K : Nat) (hb : 0 < b) (hab : 3 * a < 4 * b)
    (hK_ge : 2048 * b ^ 3 + 100 ≤ K)
    (v N : Nat) (hv : K ^ 3 ≤ v) (A : Fin N → Fin (v + 2) → Fin v)
    (hCA : IsCoveringArray N (v + 2) v A) :
    v * v ≤ N ∧ a ^ 3 * v ^ 2 ≤ b ^ 3 * (N - v * v) ^ 3 := by
  have hK100 : 100 ≤ K := by omega
  have hK3ge : 1000000 ≤ v := by
    have h1 : 100 ^ 3 ≤ K ^ 3 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul hK100 hK100) hK100
    exact Nat.le_trans h1 hv
  have hk : 2 ≤ v + 2 := by omega
  have hv1 : 1 ≤ v := by omega
  have hNpos1 := ca_v_plus_2_E_pos hCA (by omega)
  refine ⟨by omega, ?_⟩
  let E := N - v * v
  have hN : N = v * v + E := by omega
  have hEpos : 1 ≤ E := by omega
  by_cases hgoal : a ^ 3 * v ^ 2 ≤ b ^ 3 * E ^ 3
  · exact hgoal
  · exfalso
    have hlt : b ^ 3 * E ^ 3 < a ^ 3 * v ^ 2 := Nat.lt_of_not_le hgoal
    have ha_lt_2b : a < 2 * b := by omega
    -- Show K * E < 2 * v
    have hKE : K * E < 2 * v := by
      by_cases h : K * E < 2 * v
      · exact h
      · have hge : 2 * v ≤ K * E := Nat.le_of_not_lt h
        have hbKE : 2 * b * v ≤ b * K * E := by
          calc 2 * b * v = b * (2 * v) := by ac_rfl
            _ ≤ b * (K * E) := Nat.mul_le_mul_left b hge
            _ = b * K * E := (Nat.mul_assoc b K E).symm
        have ha_le : a * v ≤ b * K * E := by
          have : a * v ≤ 2 * b * v := Nat.mul_le_mul_right v (Nat.le_of_lt ha_lt_2b)
          exact Nat.le_trans this hbKE
        have hcube : (a * v) ^ 3 ≤ (b * K * E) ^ 3 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          exact Nat.mul_le_mul (Nat.mul_le_mul ha_le ha_le) ha_le
        have hl : (a * v) ^ 3 = a ^ 3 * v ^ 2 * v := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
        have hr : (b * K * E) ^ 3 = K ^ 3 * (b ^ 3 * E ^ 3) := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
        rw [hl, hr] at hcube
        have hstrict : K ^ 3 * (b ^ 3 * E ^ 3) < v * (a ^ 3 * v ^ 2) := by
          have h1 : K ^ 3 * (b ^ 3 * E ^ 3) ≤ v * (b ^ 3 * E ^ 3) := Nat.mul_le_mul_right _ hv
          have h2 : v * (b ^ 3 * E ^ 3) < v * (a ^ 3 * v ^ 2) := Nat.mul_lt_mul_of_pos_left hlt (by omega)
          exact Nat.lt_of_le_of_lt h1 h2
        rw [Nat.mul_comm v (a ^ 3 * v ^ 2)] at hstrict
        omega
    have hgap : 27 * a ^ 3 + 1 ≤ 64 * b ^ 3 := by
      have h1 : 3 * a + 1 ≤ 4 * b := by omega
      have h3 : (3 * a + 1) ^ 3 ≤ (4 * b) ^ 3 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        exact Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h1
      have hge1 : ∀ x : Nat, x * x * x + 1 ≤ (x + 1) * (x + 1) * (x + 1) := by
        intro x
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        have hx2 : 0 ≤ x * x := Nat.zero_le _
        omega
      have hl1 : (3 * a) * (3 * a) * (3 * a) + 1 ≤ (3 * a + 1) ^ 3 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        exact hge1 (3 * a)
      have hl2 : (3 * a) * (3 * a) * (3 * a) = 27 * a ^ 3 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        have h27 : (3 : Nat) * 3 * 3 = 27 := rfl
        rw [← h27]; ac_rfl
      have hr : (4 * b) ^ 3 = 64 * b ^ 3 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        have h64 : (4 : Nat) * 4 * 4 = 64 := rfl
        rw [← h64]; ac_rfl
      rw [hl2] at hl1
      rw [hr] at h3
      exact Nat.le_trans hl1 h3
    have hE_small : 4 * E < v := by
      have h100 : 100 * E ≤ K * E := Nat.mul_le_mul_right E hK100
      omega
    -- Set Δ = v - 1 - E >= 1
    let Δ := v - 1 - E
    have hΔpos : 1 ≤ Δ := by omega
    have hΔ : Δ + (N - 1) = (v + 2) * (v - 1) := by
      have hv' : (v - 1) + 1 = v := by omega
      have h1 : (v + 2) * (v - 1) + (v + 2) = (v + 2) * v := by
        calc (v + 2) * (v - 1) + (v + 2) = (v + 2) * ((v - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = (v + 2) * v := by rw [hv']
      have h2 : (v + 2) * v = v * v + 2 * v := by rw [Nat.add_mul]
      have h12 : (v + 2) * (v - 1) + (v + 2) = v * v + 2 * v := Eq.trans h1 h2
      have hvv : 1 ≤ v * v := Nat.mul_pos hv1 hv1
      dsimp only [Δ]
      rw [hN]
      omega
    have hK_le_v : K ≤ v := by
      have h1 : K ≤ K * K * K := by
        have hK1 : 1 ≤ K := by omega
        calc K = K * 1 * 1 := by simp
          _ ≤ K * K * K := Nat.mul_le_mul (Nat.mul_le_mul_left K hK1) hK1
      have hpow : K ^ 3 = K * K * K := by simp [Nat.pow_succ]
      rw [hpow] at hv
      exact Nat.le_trans h1 hv
    let v3 := v * v * v
    have hKP_ge : (2 * K - 9) * v3 + K * ((v + 2) * (v + 1) * E) ≤ K * (2 * Δ * N) := by
      have h1 : Δ + (1 + E) = v := by omega
      have hLHS1 : 2 * K * Δ * (v * v) + 2 * K * (1 + E) * (v * v) = 2 * K * v3 := by
        rw [← Nat.add_mul, ← Nat.mul_add, h1]; dsimp only [v3]; ac_rfl
      have hLHS2 : 2 * K * Δ * (v * v) ≤ K * (2 * Δ * N) := by
        calc 2 * K * Δ * (v * v) = K * (2 * Δ * (v * v)) := by ac_rfl
          _ ≤ K * (2 * Δ * (v * v + E)) := Nat.mul_le_mul_left K (Nat.mul_le_mul_left (2 * Δ) (Nat.le_add_right _ _))
          _ = K * (2 * Δ * N) := by rw [← hN]
      have hsub1 : 2 * K * (1 + E) * (v * v) ≤ 6 * v3 := by
        have hexp : 2 * K * (1 + E) * (v * v) = 2 * K * (v * v) + 2 * (K * E) * (v * v) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
          have hc : 2 * K * E * (v * v) = 2 * (K * E) * (v * v) := by ac_rfl
          rw [hc]
        have ha1 : 2 * K * (v * v) ≤ 2 * v3 := by
          have : 2 * K * (v * v) ≤ 2 * v * (v * v) :=
            Nat.mul_le_mul_right (v * v) (Nat.mul_le_mul_left 2 hK_le_v)
          have hr : 2 * v * (v * v) = 2 * v3 := by dsimp only [v3]; ac_rfl
          omega
        have ha2 : 2 * (K * E) * (v * v) ≤ 4 * v3 := by
          have : 2 * (K * E) * (v * v) ≤ 2 * (2 * v) * (v * v) :=
            Nat.mul_le_mul_right (v * v) (Nat.mul_le_mul_left 2 (Nat.le_of_lt hKE))
          have hr : 2 * (2 * v) * (v * v) = 4 * v3 := by
            have h4 : (2 : Nat) * 2 = 4 := rfl
            rw [← h4]; dsimp only [v3]; ac_rfl
          omega
        omega
      have hsub2 : K * ((v + 2) * (v + 1) * E) ≤ 3 * v3 := by
        have hvv : 2 * ((v + 2) * (v + 1)) ≤ 3 * (v * v) := by
          have hexp : (v + 2) * (v + 1) = v * v + 3 * v + 2 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one]
            omega
          have h6v : 6 * v + 4 ≤ v * v := by
            have h1' : 7 * v ≤ v * v := Nat.mul_le_mul_right v (by omega)
            omega
          omega
        calc K * ((v + 2) * (v + 1) * E)
            = (K * E) * ((v + 2) * (v + 1)) := by ac_rfl
          _ ≤ (2 * v) * ((v + 2) * (v + 1)) := Nat.mul_le_mul_right _ (Nat.le_of_lt hKE)
          _ = v * (2 * ((v + 2) * (v + 1))) := by ac_rfl
          _ ≤ v * (3 * (v * v)) := Nat.mul_le_mul_left v hvv
          _ = 3 * v3 := by dsimp only [v3]; ac_rfl
      have h2K9 : (2 * K - 9) * v3 + 9 * v3 = 2 * K * v3 := by
        rw [← Nat.add_mul]
        have : 2 * K - 9 + 9 = 2 * K := by omega
        rw [this]
      omega
    -- Hence (v+2)*(v+1)*E <= 2*Δ*N
    have hQle : (v + 2) * (v + 1) * E ≤ 2 * Δ * N := by
      have hKle : K * ((v + 2) * (v + 1) * E) ≤ K * (2 * Δ * N) :=
        Nat.le_trans (Nat.le_add_left _ _) hKP_ge
      exact Nat.le_of_mul_le_mul_left hKle (by omega)
    let P := 2 * Δ * N - (v + 2) * (v + 2 - 1) * E
    have hPdef : P + (v + 2) * (v + 2 - 1) * E = 2 * Δ * N := by
      have hk1 : v + 2 - 1 = v + 1 := by omega
      show (2 * Δ * N - (v + 2) * (v + 2 - 1) * E) + (v + 2) * (v + 2 - 1) * E = 2 * Δ * N
      rw [hk1]
      exact Nat.sub_add_cancel hQle
    have ht1 := t1_poly A hCA hk hv1 hEpos hN hΔ hΔpos hPdef
    have hKP : (2 * K - 9) * v3 ≤ K * P := by
      have hk1 : v + 2 - 1 = v + 1 := by omega
      have hsub : (v + 2) * (v + 1) * E + P = 2 * Δ * N := by
        show (v + 2) * (v + 1) * E + (2 * Δ * N - (v + 2) * (v + 2 - 1) * E) = 2 * Δ * N
        rw [hk1]; omega
      have hm : K * ((v + 2) * (v + 1) * E) + K * P = K * (2 * Δ * N) := by
        rw [← Nat.mul_add, hsub]
      omega
    -- Cube lower bound: (64 * K - 864) * K^2 <= 8 * (2 * K - 9)^3
    have hcube_lb : (64 * K - 864) * (K * K) ≤ 8 * (2 * K - 9) ^ 3 := by
      let u := 2 * K - 9
      have h2K : u + 9 = 2 * K := by omega
      have hsq : u * u + 18 * u + 81 = 4 * (K * K) := by
        have h1 : (u + 9) * (u + 9) = (2 * K) * (2 * K) := by rw [h2K]
        have hl : (u + 9) * (u + 9) = u * u + 18 * u + 81 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have hc : 9 * u = u * 9 := Nat.mul_comm 9 u
          omega
        have hr : (2 * K) * (2 * K) = 4 * (K * K) := by
          have h4 : (2 : Nat) * 2 = 4 := rfl
          rw [← h4]; ac_rfl
        omega
      have hcb : u * u * u + 27 * (u * u) + 243 * u + 729 = 8 * (K * K * K) := by
        have h1 : (u + 9) * ((u + 9) * (u + 9)) = (2 * K) * ((2 * K) * (2 * K)) := by rw [h2K]
        have hl : (u + 9) * ((u + 9) * (u + 9)) = u * u * u + 27 * (u * u) + 243 * u + 729 := by
          have hs : (u + 9) * (u + 9) = u * u + 18 * u + 81 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
            have hc : 9 * u = u * 9 := Nat.mul_comm 9 u
            omega
          rw [hs, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
          have t1 : u * (18 * u) = 18 * (u * u) := by ac_rfl
          have t2 : 9 * (18 * u) = 162 * u := by
            have : (9 : Nat) * 18 = 162 := rfl
            rw [← Nat.mul_assoc, this]
          have t3 : u * (u * u) = u * u * u := (Nat.mul_assoc u u u).symm
          rw [t1, t2, t3]
          omega
        have hr : (2 * K) * ((2 * K) * (2 * K)) = 8 * (K * K * K) := by
          have h8 : (2 : Nat) * 2 * 2 = 8 := rfl
          rw [← h8]; ac_rfl
        omega
      have h27sq : 27 * (u * u) + 486 * u + 2187 = 108 * (K * K) := by
        have hm : 27 * (u * u + 18 * u + 81) = 27 * (4 * (K * K)) := congrArg (27 * ·) hsq
        rw [Nat.mul_add, Nat.mul_add] at hm
        have c1 : 27 * (18 * u) = 486 * u := by
          have : (27 : Nat) * 18 = 486 := rfl
          rw [← Nat.mul_assoc, this]
        have c2 : (27 : Nat) * 81 = 2187 := rfl
        have c3 : 27 * (4 * (K * K)) = 108 * (K * K) := by
          have : (27 : Nat) * 4 = 108 := rfl
          rw [← Nat.mul_assoc, this]
        rw [c1, c2, c3] at hm; exact hm
      have hcomb : 8 * (K * K * K) + 486 * K = u * u * u + 108 * (K * K) + 729 := by
        have huK : 243 * u + 2187 = 486 * K := by
          have hm : 243 * (u + 9) = 243 * (2 * K) := congrArg (243 * ·) h2K
          rw [Nat.mul_add] at hm
          have c1 : (243 : Nat) * 9 = 2187 := rfl
          have c2 : 243 * (2 * K) = 486 * K := by
            have : (243 : Nat) * 2 = 486 := rfl
            rw [← Nat.mul_assoc, this]
          rw [c1, c2] at hm; exact hm
        omega
      have hpow : u ^ 3 = u * u * u := by simp [Nat.pow_succ]
      rw [hpow]
      have h64 : (64 * K - 864) * (K * K) + 864 * (K * K) = 64 * (K * K * K) := by
        rw [← Nat.add_mul]
        have h1 : 64 * K - 864 + 864 = 64 * K := by omega
        rw [h1]; ac_rfl
      omega
    -- Now assemble the lower bound on K^3 * b^3 * (8 * P^3)
    let v9 := v3 * v3 * v3
    let K2 := K * K
    let b3 := b ^ 3
    have hLHS_all : b3 * (64 * K - 864) * K2 * v9 ≤ K ^ 3 * b3 * (8 * P ^ 3) := by
      have hKP3 : ((2 * K - 9) * v3) ^ 3 ≤ (K * P) ^ 3 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        exact Nat.mul_le_mul (Nat.mul_le_mul hKP hKP) hKP
      have hl1 : ((2 * K - 9) * v3) ^ 3 = (2 * K - 9) ^ 3 * v9 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; dsimp only [v9]; ac_rfl
      have hr1 : (K * P) ^ 3 = K ^ 3 * P ^ 3 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      rw [hl1, hr1] at hKP3
      calc b3 * (64 * K - 864) * K2 * v9
          = b3 * v9 * ((64 * K - 864) * K2) := by
              rw [Nat.mul_assoc b3 (64 * K - 864) K2, Nat.mul_right_comm b3 ((64 * K - 864) * K2) v9]
        _ ≤ b3 * v9 * (8 * (2 * K - 9) ^ 3) := Nat.mul_le_mul_left _ hcube_lb
        _ = b3 * 8 * ((2 * K - 9) ^ 3 * v9) := by ac_rfl
        _ ≤ b3 * 8 * (K ^ 3 * P ^ 3) := Nat.mul_le_mul_left _ hKP3
        _ = K ^ 3 * b3 * (8 * P ^ 3) := by ac_rfl
    -- Upper bound on K^3 * b^3 * RHS(t1_poly):
    have hΔle : Δ ≤ v := by omega
    have hk4 : K * ((v + 2) ^ 3 * (v + 2 - 1)) ≤ (K + 8) * (v * v * v * v) := by
      have hk1 : v + 2 - 1 = v + 1 := by omega
      rw [hk1]
      have hpoly : (v + 2) ^ 3 * (v + 1) ≤ (v + 8) * v3 := by
        have hsq : (v + 2) * (v + 2) = v * v + 4 * v + 4 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have hc : 2 * v = v * 2 := Nat.mul_comm 2 v
          omega
        have hcb : (v + 2) ^ 3 = v3 + 6 * (v * v) + 12 * v + 8 := by
          have hp : (v + 2) ^ 3 = (v + 2) * ((v + 2) * (v + 2)) := by
            simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
          rw [hp, hsq, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
          have t1 : v * (4 * v) = 4 * (v * v) := by ac_rfl
          have t2 : v * (v * v) = v3 := by dsimp only [v3]; ac_rfl
          rw [t1, t2]; omega
        rw [hcb, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.add_mul]
        have t1 : 6 * (v * v) * v = 6 * v3 := by dsimp only [v3]; ac_rfl
        have t2 : 12 * v * v = 12 * (v * v) := by ac_rfl
        have htail : 18 * (v * v) + 20 * v + 8 ≤ v3 := by
          have hv2 : 20 * v + 8 ≤ 2 * (v * v) := by
            have : 21 * v ≤ v * v := Nat.mul_le_mul_right v (by omega)
            omega
          have hv3 : 20 * (v * v) ≤ v3 := by
            calc 20 * (v * v) = (v * v) * 20 := Nat.mul_comm _ _
              _ ≤ (v * v) * v := Nat.mul_le_mul_left _ (by omega)
          omega
        have hr : (v + 8) * v3 = v3 * v + 8 * v3 := by
          rw [Nat.add_mul, Nat.mul_comm v v3]
        rw [t1, t2, hr]
        omega
      calc K * ((v + 2) ^ 3 * (v + 1))
          ≤ K * ((v + 8) * v3) := Nat.mul_le_mul_left K hpoly
        _ = (K * v + 8 * K) * v3 := by rw [← Nat.mul_assoc, Nat.mul_add]; ac_rfl
        _ ≤ (K * v + 8 * v) * v3 := Nat.mul_le_mul_right v3 (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hK_le_v) _)
        _ = (K + 8) * (v * v * v * v) := by
            rw [← Nat.add_mul]
            have : v * v3 = v * v * v * v := by dsimp only [v3]; ac_rfl
            rw [Nat.mul_assoc, this]
    have hKvE : K * (v + E) ≤ (K + 2) * v := by
      rw [Nat.mul_add, Nat.add_mul]
      have : K * E ≤ 2 * v := Nat.le_of_lt hKE
      omega
    have hKvE2 : (K * (v + E)) ^ 2 ≤ (K + 2) ^ 2 * (v * v) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      calc (K * (v + E)) * (K * (v + E))
          ≤ ((K + 2) * v) * ((K + 2) * v) := Nat.mul_le_mul hKvE hKvE
        _ = (K + 2) * (K + 2) * (v * v) := by ac_rfl
    have hKpoly : (K + 8) * (K + 2) ^ 2 ≤ (K + 13) * K2 := by
      have hp : (K + 2) ^ 2 = K2 + 4 * K + 4 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have hc : 2 * K = K * 2 := Nat.mul_comm 2 K
        dsimp only [K2]; omega
      rw [hp, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have t1 : K * (4 * K) = 4 * K2 := by dsimp only [K2]; ac_rfl
      have t2 : 8 * (4 * K) = 32 * K := by
        have : (8 : Nat) * 4 = 32 := rfl
        rw [← Nat.mul_assoc, this]
      have htail : 36 * K + 32 ≤ K2 := by
        have h1 : 37 * K ≤ K2 := Nat.mul_le_mul_right K (by omega)
        omega
      have hr : (K + 13) * K2 = K * K2 + 13 * K2 := Nat.add_mul K 13 K2
      rw [t1, t2, hr]
      omega
    have hRHS_lt : K ^ 3 * b3 * (27 * Δ * (v + 2) ^ 3 * (v + 2 - 1) * (v + E) ^ 2 * E ^ 3)
                   < 27 * a ^ 3 * (K + 13) * K2 * v9 := by
      have hrearr : K ^ 3 * b3 * (27 * Δ * (v + 2) ^ 3 * (v + 2 - 1) * (v + E) ^ 2 * E ^ 3) =
          (27 * Δ * (K * ((v + 2) ^ 3 * (v + 2 - 1))) * (K * (v + E)) ^ 2) * (b3 * E ^ 3) := by
        have hK3 : K ^ 3 = K * (K * K) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
        have hsq : (K * (v + E)) ^ 2 = (K * K) * (v + E) ^ 2 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
        rw [hK3, hsq]; ac_rfl
      rw [hrearr]
      have hfac_le : 27 * Δ * (K * ((v + 2) ^ 3 * (v + 2 - 1))) * (K * (v + E)) ^ 2 ≤
                     27 * v * ((K + 8) * (v * v * v * v)) * ((K + 2) ^ 2 * (v * v)) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 27 hΔle) hk4) hKvE2
      have hfac_pos : 0 < 27 * v * ((K + 8) * (v * v * v * v)) * ((K + 2) ^ 2 * (v * v)) := by
        have hvpos : 0 < v := by omega
        have h1 : 0 < v * v := Nat.mul_pos hvpos hvpos
        have h2 : 0 < v * v * v * v := Nat.mul_pos (Nat.mul_pos h1 hvpos) hvpos
        have h3 : 0 < (K + 2) ^ 2 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; exact Nat.mul_pos (by omega) (by omega)
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hvpos) (Nat.mul_pos (by omega) h2)) (Nat.mul_pos h3 h1)
      have hstep1 : (27 * Δ * (K * ((v + 2) ^ 3 * (v + 2 - 1))) * (K * (v + E)) ^ 2) * (b3 * E ^ 3)
          ≤ (27 * v * ((K + 8) * (v * v * v * v)) * ((K + 2) ^ 2 * (v * v))) * (b3 * E ^ 3) :=
        Nat.mul_le_mul_right _ hfac_le
      have hstep2 : (27 * v * ((K + 8) * (v * v * v * v)) * ((K + 2) ^ 2 * (v * v))) * (b3 * E ^ 3)
          < (27 * v * ((K + 8) * (v * v * v * v)) * ((K + 2) ^ 2 * (v * v))) * (a ^ 3 * v ^ 2) :=
        Nat.mul_lt_mul_of_pos_left hlt hfac_pos
      have hstep3 : (27 * v * ((K + 8) * (v * v * v * v)) * ((K + 2) ^ 2 * (v * v))) * (a ^ 3 * v ^ 2)
          ≤ 27 * a ^ 3 * (K + 13) * K2 * v9 := by
        have hv9_eq : v * (v * v * v * v) * (v * v) * (v ^ 2) = v9 := by
          have hv2p : v ^ 2 = v * v := by simp [Nat.pow_succ]
          rw [hv2p]
          have hv4 : v * v * v * v = v3 * v := rfl
          have h5 : v * (v3 * v) * (v * v) * (v * v) = v3 * (v * v * v) * (v * v * v) := by ac_rfl
          rw [hv4, h5]
        have hl : (27 * v * ((K + 8) * (v * v * v * v)) * ((K + 2) ^ 2 * (v * v))) * (a ^ 3 * v ^ 2) =
                  (27 * a ^ 3 * v9) * ((K + 8) * (K + 2) ^ 2) := by
          rw [← hv9_eq]; ac_rfl
        have hr : 27 * a ^ 3 * (K + 13) * K2 * v9 = (27 * a ^ 3 * v9) * ((K + 13) * K2) := by ac_rfl
        rw [hl, hr]
        exact Nat.mul_le_mul_left _ hKpoly
      exact Nat.lt_of_le_of_lt hstep1 (Nat.lt_of_lt_of_le hstep2 hstep3)
    have hlt_all : b3 * (64 * K - 864) * (K2 * v9) < 27 * a ^ 3 * (K + 13) * (K2 * v9) := by
      have hm := Nat.mul_le_mul_left (K ^ 3 * b3) ht1
      have h1 := Nat.lt_of_le_of_lt (Nat.le_trans hLHS_all hm) hRHS_lt
      have hl : b3 * (64 * K - 864) * K2 * v9 = b3 * (64 * K - 864) * (K2 * v9) := Nat.mul_assoc _ _ _
      have hr : 27 * a ^ 3 * (K + 13) * K2 * v9 = 27 * a ^ 3 * (K + 13) * (K2 * v9) := Nat.mul_assoc _ _ _
      rw [← hl, ← hr]; exact h1
    have hlt_cancel : b3 * (64 * K - 864) < 27 * a ^ 3 * (K + 13) :=
      Nat.lt_of_mul_lt_mul_right hlt_all
    -- Final contradiction with hgap (27*a^3 + 1 <= 64*b^3) and K >= 2048*b^3 + 100
    have hbd1 : 27 * a ^ 3 * (K + 13) + (K + 13) ≤ 64 * b3 * (K + 13) := by
      have hl : 27 * a ^ 3 * (K + 13) + (K + 13) = (27 * a ^ 3 + 1) * (K + 13) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hl]
      exact Nat.mul_le_mul_right (K + 13) hgap
    have hbd2 : b3 * (64 * K - 864) + 864 * b3 = 64 * b3 * K := by
      have hl : b3 * (64 * K - 864) + 864 * b3 = b3 * (64 * K - 864 + 864) := by
        rw [Nat.mul_add, Nat.mul_comm 864 b3]
      have h1 : 64 * K - 864 + 864 = 64 * K := by omega
      rw [hl, h1]; ac_rfl
    have hbd3 : 64 * b3 * (K + 13) = 64 * b3 * K + 832 * b3 := by
      rw [Nat.mul_add]
      have : 64 * b3 * 13 = 832 * b3 := by
        have h832 : (64 : Nat) * 13 = 832 := rfl
        rw [← h832]; ac_rfl
      rw [this]
    omega

/-- For every rational `a / b < 4 / 3` (`0 < b`, `3 * a < 4 * b`), there exists `v0`
    such that every `CA(N; 2, v+2, v)` with `v >= v0` satisfies `a^3 * v^2 <= b^3 * (N - v^2)^3`. -/
theorem can_v_plus_2_liminf_four_thirds (a b : Nat) (hb : 0 < b) (hab : 3 * a < 4 * b) :
    ∃ v0 : Nat, ∀ v N : Nat, v0 ≤ v → ∀ A : Fin N → Fin (v + 2) → Fin v,
      IsCoveringArray N (v + 2) v A → v * v ≤ N ∧ a ^ 3 * v ^ 2 ≤ b ^ 3 * (N - v * v) ^ 3 :=
  ⟨(2048 * b ^ 3 + 100) ^ 3, fun v N hv A hCA =>
    can_v_plus_2_liminf_aux a b (2048 * b ^ 3 + 100) hb hab (Nat.le_refl _) v N hv A hCA⟩

#print axioms t1_poly
#print axioms t1_nat
#print axioms can_v_plus_2_ge_v23_large
#print axioms can_v_plus_2_ge_v23
#print axioms can_v_plus_2_liminf_four_thirds

end CoveringArrayLowerBound

