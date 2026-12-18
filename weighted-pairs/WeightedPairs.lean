/-!
# A weighted count of repeated pairs in strength-two covering arrays

Core Lean 4.37.0. The final theorem is weighted_pairs.
The definition and initial counting lemmas through sum_rowH_le are from
cbnnexus/covering-array-excess, Solution.lean, commit 2e7693f (MIT, Multipass AI, LLC).
The sections on wt, dual_rows and the supporting line are the new proof.
All sums over pairs of columns use ordered pairs.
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

end CoveringArrayCounts


/-! ## Common denominators for d / (1 + d)

For a covering array every cell excess d is at most E. Taking M = (E+1)!
makes the quotient exact. Only the upper bound is needed for sum_price_le.
-/
def wt (M d : Nat) := M*d / (1+d)
theorem wt_bound (M d : Nat) : (1+d)*wt M d ≤ M*d := Nat.mul_div_le _ _

def denom : Nat → Nat
| 0 => 1
| e+1 => (e+2)*denom e

theorem denom_pos (e : Nat) : 0 < denom e := by
  induction e with
  | zero => exact Nat.zero_lt_one
  | succ e h => exact Nat.mul_pos (by omega : 0 < e+2) h

theorem denom_dvd {d e : Nat} (h : d ≤ e) : 1+d ∣ denom e := by
  induction e with
  | zero => have : d = 0 := by omega
            simp [this,denom]
  | succ e ih =>
    rw [denom]
    by_cases hd : d ≤ e
    · exact Nat.dvd_trans (ih hd) (Nat.dvd_mul_left _ _)
    · rw [show 1+d=e+2 by omega]
      exact Nat.dvd_mul_right _ _

theorem twice (x y : Nat) : 2*x*y ≤ x*x+y*y := by
  rcases Nat.le_total x y with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    grind
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    grind

/-- Clear denominators in the square (p - q(1+d))² ≥ 0 weighted by d/(1+d). -/
theorem dual {E d : Nat} (hd : d ≤ E) (p q : Nat) :
    2*p*q*denom E*d ≤ p*p*wt (denom E) d + q*q*denom E*(d+d*d) := by
  have hw : (1+d)*wt (denom E) d = denom E*d :=
    Nat.mul_div_cancel' (Nat.dvd_trans (denom_dvd hd) (Nat.dvd_mul_right _ _))
  apply Nat.le_of_mul_le_mul_left (c:=1+d) _ (by omega)
  calc
    _ = denom E*d*(2*p*(q*(1+d))) := by grind
    _ ≤ denom E*d*(p*p+q*(1+d)*(q*(1+d))) :=
      Nat.mul_le_mul_left _ (twice p (q*(1+d)))
    _ = p*p*((1+d)*wt (denom E) d) + (1+d)*(q*q*denom E*(d+d*d)) := by rw [hw]; grind
    _ = _ := by grind

variable {N k v : Nat} (A : Fin N → Fin k → Fin v)

def price (M : Nat) (r : Fin N) : Nat :=
  finSum k (fun i => finSum k (fun j =>
    if i ≠ j then wt M (cellExcess A i j (A r i) (A r j)) else 0))

theorem sum_price_le (hCA : IsCoveringArray N k v A) (hk : 2 ≤ k) {E : Nat} (hN : N = v * v + E)
    (M : Nat) :
    finSum N (fun r => price A M r) ≤ k * (k - 1) * M * E := by
  unfold price
  rw [finSum_swap]
  have hcol1 : ∀ i : Fin k,
      finSum N (fun r => finSum k (fun j =>
        if i ≠ j then wt M (cellExcess A i j (A r i) (A r j)) else 0)) ≤
      (k - 1) * M * E := by
    intro i
    rw [finSum_swap]
    have hpair : ∀ j : Fin k,
        finSum N (fun r => if i ≠ j then wt M (cellExcess A i j (A r i) (A r j)) else 0) ≤
        (if i ≠ j then M * E else 0) := by
      intro j
      by_cases hij : i ≠ j
      · rw [ite_eq_left hij]
        have hrew : finSum N (fun r => wt M (cellExcess A i j (A r i) (A r j))) =
            finSum v (fun x => finSum v (fun y =>
              cellSize A i j x y * wt M (cellExcess A i j x y))) := by
          have h1 : ∀ r : Fin N, wt M (cellExcess A i j (A r i) (A r j)) =
              finSum v (fun x => finSum v (fun y =>
                if A r i = x ∧ A r j = y then wt M (cellExcess A i j x y) else 0)) := by
            intro r
            have hinner : ∀ x : Fin v,
                finSum v (fun y => if A r i = x ∧ A r j = y then wt M (cellExcess A i j x y) else 0) =
                (if A r i = x then wt M (cellExcess A i j x (A r j)) else 0) := by
              intro x
              by_cases hx : A r i = x
              · simp only [hx, true_and, ite_true]
                exact finSum_ite_eq_rev (A r j) (fun y => wt M (cellExcess A i j x y))
              · simp only [hx, false_and, ite_false]
                rw [finSum_const]; simp
            rw [finSum_congr hinner]
            exact (finSum_ite_eq_rev (A r i) (fun x => wt M (cellExcess A i j x (A r j)))).symm
          rw [finSum_congr h1, finSum_swap]
          apply finSum_congr; intro x
          rw [finSum_swap]
          apply finSum_congr; intro y
          unfold cellSize
          rw [← finSum_mul_right]
          apply finSum_congr; intro r
          by_cases h : A r i = x ∧ A r j = y <;> simp [h]
        have hdrop : finSum N (fun r => if i ≠ j then wt M (cellExcess A i j (A r i) (A r j)) else 0) =
                     finSum N (fun r => wt M (cellExcess A i j (A r i) (A r j))) :=
          finSum_congr (fun r => ite_eq_left hij)
        rw [hdrop, hrew]
        have hbd : finSum v (fun x => finSum v (fun y =>
              cellSize A i j x y * wt M (cellExcess A i j x y))) ≤
            finSum v (fun x => finSum v (fun y => M * cellExcess A i j x y)) := by
          apply finSum_le; intro x
          apply finSum_le; intro y
          rw [cellSize_eq_one_add A hCA hij x y]
          exact wt_bound M (cellExcess A i j x y)
        calc finSum v (fun x => finSum v (fun y =>
                cellSize A i j x y * wt M (cellExcess A i j x y)))
            ≤ finSum v (fun x => finSum v (fun y => M * cellExcess A i j x y)) := hbd
          _ = M * finSum v (fun x => finSum v (fun y => cellExcess A i j x y)) := by
              rw [← finSum_mul_left]
              apply finSum_congr; intro x
              rw [finSum_mul_left]
          _ = M * E := by rw [sum_cellExcess_xy A hCA hk hN hij]
      · rw [ite_eq_right hij]
        have h0 : ∀ r : Fin N, (if i ≠ j then wt M (cellExcess A i j (A r i) (A r j)) else 0) = 0 :=
          fun r => ite_eq_right hij
        rw [finSum_congr h0, finSum_const]; simp
    have hsumj := finSum_le hpair
    have hcnt : finSum k (fun j => if i ≠ j then M * E else 0) = (k - 1) * (M * E) := by
      have hsp := finSum_ne_add_self i (fun _ => M * E)
      have hsw : finSum k (fun j => if i ≠ j then M * E else 0) =
                 finSum k (fun j => if j ≠ i then M * E else 0) := by
        apply finSum_congr; intro j
        by_cases h : i = j
        · subst h; simp
        · have h2 : j ≠ i := fun he => h he.symm
          simp [h, h2]
      rw [finSum_const] at hsp
      rw [hsw]
      have hk' : k = (k - 1) + 1 := by omega
      have hkm : k * (M * E) = (k - 1) * (M * E) + M * E := by
        calc k * (M * E) = ((k - 1) + 1) * (M * E) := by rw [← hk']
          _ = (k - 1) * (M * E) + M * E := by rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [hcnt, ← Nat.mul_assoc] at hsumj
    exact hsumj
  calc finSum k (fun i => finSum N (fun r => finSum k (fun j =>
          if i ≠ j then wt M (cellExcess A i j (A r i) (A r j)) else 0)))
      ≤ finSum k (fun _ => (k - 1) * M * E) := finSum_le hcol1
    _ = k * ((k - 1) * M * E) := finSum_const k _
    _ = k * (k - 1) * M * E := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]




theorem dual_rows (hCA : IsCoveringArray N k v A) (hk : 2 ≤ k)
    {E : Nat} (hN : N = v*v+E) (r : Fin N) (p q : Nat) :
    2*p*q*denom E*rowR A r + q*q*denom E*rowH A r ≤
    p*p*price A (denom E) r + q*q*denom E*(rowR A r + rowH A r*rowH A r) := by
  let e := fun i => excess A i (A r i)
  let d := fun i j => cellExcess A i j (A r i) (A r j)
  let R := fun i j => if i ≠ j then d i j else 0
  let W := fun i j => if i ≠ j then wt (denom E) (d i j) else 0
  let L := 2*p*q*denom E
  let T := q*q*denom E
  have term : ∀ i j : Fin k, L*R i j + T*(if j = i then e i else 0) ≤
      p*p*W i j + T*(R i j + e i*e j) := by
    intro i j
    by_cases hij : i ≠ j
    · have hji : j ≠ i := Ne.symm hij
      simp only [R,W,ite_eq_left hij,ite_eq_right hji,Nat.mul_zero,Nat.add_zero]
      have dl : d i j ≤ e i := cellExcess_le_left A hCA hk hij _ _
      have dr : d i j ≤ e j := cellExcess_le_right A hCA hk hij _ _
      have he := finSum_term_le (fun x => excess A i x) (A r i)
      rw [sum_excess A hCA hk hN i] at he
      exact Nat.le_trans (dual (Nat.le_trans dl he) p q)
        (Nat.add_le_add_left (Nat.mul_le_mul_left T
          (Nat.add_le_add_left (Nat.mul_le_mul dl dr) _)) _)
    · have : j = i := by omega
      subst j
      have hh : e i ≤ e i*e i := by
        cases e i with
        | zero => simp
        | succ m => rw [Nat.mul_succ]; omega
      simpa [R,W] using Nat.mul_le_mul_left T hh
  have hs := finSum_le (fun i => finSum_le (term i))
  simp only [finSum_add,finSum_mul_left, finSum_ite_eq,finSum_mul_right] at hs
  exact hs


/-- The diagonal contributes at least the sum h of the symbol excesses. -/
theorem diag_rows (hCA : IsCoveringArray N k v A) (hk : 2 ≤ k) (r : Fin N) :
    rowR A r + rowH A r ≤ rowH A r * rowH A r := by
  let e := fun i => excess A i (A r i)
  let d := fun i j => cellExcess A i j (A r i) (A r j)
  let R := fun i j => if i ≠ j then d i j else 0
  have term : ∀ i j : Fin k, R i j + (if j = i then e i else 0) ≤ e i*e j := by
    intro i j
    by_cases hij : i ≠ j
    · have hji : j ≠ i := Ne.symm hij
      simp only [R,ite_eq_left hij,ite_eq_right hji,Nat.add_zero]
      have dl : d i j ≤ e i := cellExcess_le_left A hCA hk hij _ _
      have dr : d i j ≤ e j := cellExcess_le_right A hCA hk hij _ _
      exact Nat.le_trans (show d i j ≤ d i j*d i j by
        cases d i j with
        | zero => simp
        | succ m => rw [Nat.mul_succ]; omega) (Nat.mul_le_mul dl dr)
    · have : j = i := by omega
      subst j
      simp only [R,ne_eq,not_true_eq_false,ite_false,ite_true,Nat.zero_add]
      cases e i with
      | zero => simp
      | succ m => rw [Nat.mul_succ]; omega
  have hs := finSum_le (fun i => finSum_le (term i))
  simp only [finSum_add,finSum_mul_left,finSum_ite_eq,finSum_mul_right] at hs
  exact hs

/-- With R the ordered cell sum and b the scaled price, use the dual bound at
p = a+h+h² and q = a+2h. The resulting necessary condition is b/M ≥ q²/p. -/
theorem local_price {a h R b M : Nat} (ha : 4 ≤ a)
    (hr : a+2*h ≤ R) (hd : R+h ≤ h*h)
    (hs : ∀ p q : Nat, 2*p*q*M*R+q*q*M*h ≤ p*p*b+q*q*M*(R+h*h)) :
    M*(a+2*h)*(a+2*h) ≤ b*(a+h+h*h) := by
  let p := a+h+h*h
  let q := a+2*h
  have hqp : q ≤ p := by unfold q p; omega
  have hq : q ≤ R := hr
  have ht := Nat.mul_le_mul_left (q*M) (Nat.mul_le_mul
    (show q ≤ 2*p by omega) (show R-q ≤ R-q by omega))
  have hr' : R=q+(R-q) := by omega
  apply Nat.le_of_mul_le_mul_left (c:=p) _ (by unfold p; omega)
  have he := hs p q
  have aux : p+h = q+h*h := by unfold p q; omega
  generalize R-q = w at ht hr'
  rw [hr'] at he
  change p*(M*q*q) ≤ p*(b*p)
  have hu := congrArg (fun x => q*q*M*x) aux
  grind

theorem h_min {n H a : Nat} {f : Fin n → Nat} (hn : 0<n)
    (ha : 4 ≤ a) (hh : ∀ i, a+3*f i ≤ f i*f i) (ht : finSum n f ≤ H) :
    a*n*n+3*H*n ≤ H*H ∧ 4*n ≤ H := by
  have hex : ∃ i, n*f i ≤ H := by
    apply Classical.byContradiction; intro hx
    have hi : ∀ i, H+1 ≤ n*f i := by
      intro i
      exact Nat.lt_of_not_le (fun h => hx ⟨i,h⟩)
    have hs := finSum_le hi
    rw [finSum_const, finSum_mul_left] at hs
    have := Nat.le_of_mul_le_mul_left hs hn
    omega
  obtain ⟨i,hi⟩ := hex
  have hv := hh i
  have hl : 4 ≤ f i := by
    by_cases h : f i ≤ 3
    · have := Nat.mul_le_mul_right (f i) h
      omega
    · omega
  have h4 := Nat.mul_le_mul_right n hl
  rw [Nat.mul_comm (f i)] at h4
  have h1 := Nat.mul_le_mul_left (n*n) hv
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hi
  have h3 := Nat.mul_le_mul_left w (show 3*n ≤ H+n*f i by omega)
  constructor
  · rw [hw] at h3 ⊢
    grind
  · omega

set_option maxHeartbeats 2000000

/-! ## A supporting line for f(t) = (a+2t)²/(a+t+t²)

The argument z/n is rational. The functions den and num scale by n²,
and slope is the numerator of -f'(x/n) scaled by n³ before dividing by
the square of the unscaled denominator. The proof clears all denominators.
-/
def den (a n z : Nat) := a*n*n+z*n+z*z
def num (a n z : Nat) := (a*n+2*z)*(a*n+2*z)
def slope (a n x : Nat) := (4*a-4)*n*(x*x-a*n*n)+a*(a-4)*n*n*(2*x+n)

theorem remainder {a n x y : Nat} (ha : 4 ≤ a) (hx : a*n*n+3*x*n ≤ x*x)
    (hy : 4*n ≤ y) (hn : 4*n ≤ x) :
    (4*a-4)*n*(a*n*n*(2*x+n)) ≤ slope a n x * y + a*(a-4)*n*n*(x*x-a*n*n) := by
  let D := x*x-a*n*n
  have hD : 3*x*n ≤ D := by unfold D; omega
  have h4 := Nat.mul_le_mul_left (a-4) hy
  have h5 : (4*a-4)*n ≤ (a-4)*y + 12*n := by
    have hu := congrArg (fun z => z*n) (show a-4+4=a by omega)
    have hv := congrArg (fun z => z*n) (show 4*a-4+4=4*a by omega)
    grind
  have h6 := Nat.mul_le_mul_right (a*n*n*(2*x+n)) h5
  have h7 : 12*n*(a*n*n*(2*x+n)) ≤ (4*a-4)*n*D*y := by
    have h1 := Nat.mul_le_mul_left (12*n*(a*n*n)) (show 2*x+n ≤ 3*x by omega)
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right n
      (show 3*a ≤ 4*a-4 by omega)) hD) hy
    grind
  change _ ≤ ((4*a-4)*n*D+a*(a-4)*n*n*(2*x+n))*y + a*(a-4)*n*n*D
  grind

theorem tangent {a n x y : Nat} (ha : 4 ≤ a) (hx : a*n*n+3*x*n ≤ x*x)
    (hy : 4*n ≤ y) (hn : 4*n ≤ x) :
    (num a n x*den a n x + slope a n x*x)*den a n y ≤
      den a n x*den a n x*num a n y + slope a n x*y*den a n y := by
  have hd : x*x-a*n*n+a*n*n=x*x := by omega
  have hb : 4*a-4+4=4*a := by omega
  have hc : a-4+4=a := by omega
  have hrem := remainder ha hx hy hn
  have hs := twice x y
  obtain ⟨d,hdd⟩ := Nat.exists_eq_add_of_le hs
  have ht := Nat.mul_le_mul_left d hrem
  have identity :
      (num a n x*den a n x+slope a n x*x)*den a n y +
        d*(slope a n x*y+a*(a-4)*n*n*(x*x-a*n*n)) + d*(a*(a-4)*n*n*(2*x*n+n*n)) =
      den a n x*den a n x*num a n y + slope a n x*y*den a n y +
        d*((4*a-4)*n*(a*n*n*(2*x+n))) := by
    clear ht hrem hs ha hx hy hn
    unfold num den slope
    grind (ringSteps := 200000)
  omega

theorem row_tangent {a n x h b M : Nat}
    (ha : 4 ≤ a) (hx : a*n*n+3*x*n ≤ x*x)
    (hl : a+3*h ≤ h*h) (hn : 4*n ≤ x) (hn0 : 0<n)
    (hb : M*(a+2*h)*(a+2*h) ≤ b*(a+h+h*h)) :
    M*(num a n x*den a n x+slope a n x*x) ≤
      den a n x*den a n x*b + M*slope a n x*n*h := by
  have h4 : 4 ≤ h := by
    by_cases hc : h ≤ 3
    · have := Nat.mul_le_mul_right h hc
      omega
    · omega
  have hg := tangent ha hx (Nat.mul_le_mul_right n h4) hn
  have hb' : M*num a n (h*n) ≤ b*den a n (h*n) := by
    have := Nat.mul_le_mul_right (n*n) hb
    unfold num den
    grind
  have hp : 0 < den a n (h*n) := by
    have := Nat.mul_pos (Nat.mul_pos (show 0<a by omega) hn0) hn0
    unfold den; omega
  apply Nat.le_of_mul_le_mul_right _ hp
  have l := Nat.mul_le_mul_left M hg
  have r := Nat.mul_le_mul_left (den a n x * den a n x) hb'
  generalize num a n x = V, den a n x = U, slope a n x = J,
    num a n (h*n) = W, den a n (h*n) = Z at l r ⊢
  grind

/-- A rational Cauchy bound from row and symbol counts. -/
theorem weighted_pairs {N k v : Nat} (A : Fin N → Fin k → Fin v)
    (hCA : IsCoveringArray N k v A) (hk : 2 ≤ k) (hv : 1 ≤ v)
    {E Δ : Nat} (hN : N = v*v+E)
    (hΔ : Δ+(N-1)=k*(v-1)) (hpos : 2 ≤ Δ) :
    N*(2*Δ*N+2*(k*E*(v+E)))*(2*Δ*N+2*(k*E*(v+E))) ≤
    k*(k-1)*E*(2*Δ*N*N+k*E*(v+E)*N+k*E*(v+E)*(k*E*(v+E))) := by
  let a := 2*Δ
  let x := k*E*(v+E)
  let M := denom E
  let Q := k*(k-1)*E
  have ha : 4 ≤ a := by unfold a; omega
  have hn : 0<N := by have := Nat.mul_pos hv hv; omega
  have hr : ∀ r, a+2*rowH A r ≤ rowR A r := row_agreement_ineq A hCA hk hv hΔ
  have hl : ∀ r, a+3*rowH A r ≤ rowH A r*rowH A r := by
    intro r
    have := hr r
    have := diag_rows A hCA hk r
    omega
  have hh : finSum N (rowH A) ≤ x := sum_rowH_le A hCA hk hN
  obtain ⟨hx,hx4⟩ := h_min hn ha hl hh
  have hw : ∀ r, M*(num a N x*den a N x+slope a N x*x) ≤
      den a N x*den a N x*price A M r + M*slope a N x*N*rowH A r := by
    intro r
    exact row_tangent ha hx (hl r) hx4 hn
      (local_price ha (hr r) (diag_rows A hCA hk r) (dual_rows A hCA hk hN r))
  have hlhs := finSum_le hw
  rw [finSum_const,finSum_add,finSum_mul_left,finSum_mul_left] at hlhs
  have hprice : finSum N (price A M) ≤ M*Q := by
    apply Nat.le_trans (sum_price_le A hCA hk hN M)
    exact Nat.le_of_eq (by unfold Q; ac_rfl)
  have ht := Nat.le_trans hlhs (Nat.add_le_add
    (Nat.mul_le_mul_left _ hprice) (Nat.mul_le_mul_left _ hh))
  have hp : 0<den a N x := by
    have := Nat.mul_pos (Nat.mul_pos (show 0<a by omega) hn) hn
    unfold den; omega
  suffices h : N*num a N x ≤ Q*den a N x by
    unfold num at h
    rw [← Nat.mul_assoc] at h
    exact h
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (denom_pos E) hp)
  change M*den a N x*(N*num a N x) ≤ M*den a N x*(Q*den a N x)
  generalize num a N x = V, den a N x = U, slope a N x = J at ht ⊢
  clear hlhs hw hr hl hh hx hx4 hprice hp
  grind

#print axioms weighted_pairs
end CoveringArrayLowerBound
