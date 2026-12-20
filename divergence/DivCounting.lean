/-!
Finite sums, signed neighborhoods and incidence identities.
Rows are indices and different indices may carry identical words.
-/
namespace DivCounting
set_option maxHeartbeats 2000000

def sumInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n (fun i => f i.castSucc) + f (Fin.last n)

theorem sumInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumInt n f = sumInt n g :=
  congrArg (sumInt n) (funext h)

theorem sumInt_zero (n : Nat) : sumInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumInt, ih, Int.add_zero]

theorem sumInt_eq_zero {n : Nat} {f : Fin n → Int} (h : ∀ i, f i = 0) :
    sumInt n f = 0 :=
  Eq.trans (sumInt_congr h) (sumInt_zero n)

theorem sumInt_const (n : Nat) (c : Int) : sumInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt, ih]
    have h : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [h, Int.add_mul, Int.one_mul]

theorem sumInt_add {n : Nat} (f g : Fin n → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumInt, ih]; omega

theorem sumInt_sub {n : Nat} (f g : Fin n → Int) :
    sumInt n (fun i => f i - g i) = sumInt n f - sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumInt, ih]; omega

theorem sumInt_neg {n : Nat} (f : Fin n → Int) :
    sumInt n (fun i => -f i) = -sumInt n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumInt, ih]; omega

theorem sumInt_mul_left {n : Nat} (a : Int) (f : Fin n → Int) :
    sumInt n (fun i => a * f i) = a * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => simp only [sumInt, ih, Int.mul_add]

theorem sumInt_mul_right {n : Nat} (a : Int) (f : Fin n → Int) :
    sumInt n (fun i => f i * a) = sumInt n f * a := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => simp only [sumInt, ih, Int.add_mul]

theorem sumInt_swap (n m : Nat) (f : Fin n → Fin m → Int) :
    sumInt n (fun i => sumInt m (f i)) = sumInt m (fun j => sumInt n (fun i => f i j)) := by
  induction n with
  | zero => simp [sumInt, sumInt_zero]
  | succ n ih => simp only [sumInt, ih, sumInt_add]

theorem sumInt_mono {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    sumInt n f ≤ sumInt n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih => exact Int.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem sumInt_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumInt n f := by
  rw [← sumInt_zero n]
  exact sumInt_mono h

theorem sumInt_delta {n : Nat} (j : Fin n) (val : Fin n → Int) :
    sumInt n (fun i => if i = j then val i else 0) = val j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [sumInt]
    cases j using Fin.lastCases with
    | last =>
      have h0 : sumInt n (fun i : Fin n => if i.castSucc = Fin.last n then val i.castSucc else 0) = 0 :=
        sumInt_eq_zero (fun i => by
          have hne : i.castSucc ≠ Fin.last n := by
            intro h
            have hv := congrArg Fin.val h
            simp [Fin.castSucc, Fin.last] at hv
            omega
          simp only [hne, ↓reduceIte])
      rw [h0]
      simp
    | cast j' =>
      have hne : Fin.last n ≠ j'.castSucc := by
        intro h
        have hv := congrArg Fin.val h
        simp [Fin.castSucc, Fin.last] at hv
        omega
      simp only [hne, ↓reduceIte, Int.add_zero]
      have hEq : (fun i : Fin n => if i.castSucc = j'.castSucc then val i.castSucc else 0) =
          (fun i : Fin n => if i = j' then val i.castSucc else 0) := by
        funext i
        by_cases hij : i = j'
        · subst hij; simp
        · have hne2 : i.castSucc ≠ j'.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
          simp [hij, hne2]
      rw [hEq]
      exact ih j' (fun i => val i.castSucc)

theorem sumInt_delta_sym {n : Nat} (j : Fin n) (val : Fin n → Int) :
    sumInt n (fun i => if j = i then val i else 0) = val j := by
  have h : (fun i => if j = i then val i else 0) = (fun i => if i = j then val i else 0) := by
    funext i
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := fun h => hij h.symm
      simp [hij, hji]
  rw [h]
  exact sumInt_delta j val

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem cauchy_int (n : Nat) (f : Fin n → Int) :
    sumInt n f * sumInt n f ≤ (n : Int) * sumInt n (fun i => f i * f i) := by
  have h0 : 0 ≤ sumInt n (fun i => sumInt n (fun j => (f i - f j) * (f i - f j))) :=
    sumInt_nonneg (fun i => sumInt_nonneg (fun j => int_sq_nonneg (f i - f j)))
  have hexp : ∀ i j, (f i - f j) * (f i - f j) = f i * f i + f j * f j - 2 * (f i * f j) := by
    intro i j
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hcomm : f j * f i = f i * f j := Int.mul_comm _ _
    omega
  have h1 : sumInt n (fun i => sumInt n (fun j => (f i - f j) * (f i - f j))) =
      2 * ((n : Int) * sumInt n (fun i => f i * f i) - sumInt n f * sumInt n f) := by
    rw [sumInt_congr (fun i => sumInt_congr (fun j => hexp i j))]
    simp only [sumInt_sub, sumInt_add]
    have hA : sumInt n (fun i => sumInt n (fun _ => f i * f i)) =
        (n : Int) * sumInt n (fun i => f i * f i) := by
      have hA1 : ∀ i, sumInt n (fun _ => f i * f i) = (n : Int) * (f i * f i) :=
        fun i => sumInt_const n _
      rw [sumInt_congr hA1, sumInt_mul_left]
    have hB : sumInt n (fun _ => sumInt n (fun j => f j * f j)) =
        (n : Int) * sumInt n (fun j => f j * f j) := sumInt_const n _
    have hC : sumInt n (fun i => sumInt n (fun j => 2 * (f i * f j))) =
        2 * (sumInt n f * sumInt n f) := by
      have hC1 : ∀ i, sumInt n (fun j => 2 * (f i * f j)) = 2 * (f i * sumInt n f) := by
        intro i; rw [sumInt_mul_left, sumInt_mul_left]
      rw [sumInt_congr hC1, sumInt_mul_left, sumInt_mul_right]
    rw [hA, hB, hC]
    omega
  omega

/-! ## Part 1: Signed neighborhoods -/

abbrev Mat (n : Nat) := Fin n → Fin n → Int

def Q {n : Nat} (P W : Mat n) (r i : Fin n) : Int := sumInt n (fun u => W r u * P u i)
def R {n : Nat} (P W : Mat n) (v : Int) (r s : Fin n) : Int :=
  sumInt n (fun u => W r u * (v * P s u + sumInt n (fun i => P s i * P u i)))
def mass {n : Nat} (P W : Mat n) : Int := sumInt n (fun r => sumInt n (fun s => W r s * P r s))
def inner {n : Nat} (P W : Mat n) (v : Int) : Int := sumInt n (fun r => sumInt n (fun s => W r s * R P W v r s))
def energy {n : Nat} (P W : Mat n) : Int := sumInt n (fun r => sumInt n (fun i => Q P W r i * Q P W r i))
def triangles {n : Nat} (W Z : Mat n) : Int :=
  sumInt n (fun s => sumInt n (fun r => sumInt n (fun u => W s r * W r u * Z s u)))
def active {n : Nat} (P W : Mat n) (r i : Fin n) : Int := if W r r = 0 then 0 else P r i
def budget {n : Nat} (P W : Mat n) : Int :=
  sumInt n (fun r => sumInt n (fun i => active P W r i * active P W r i))
def outerError {n : Nat} (P W : Mat n) (v : Int) : Int := sumInt n (fun r => R P W v r r)

theorem residual_eq {n : Nat} (P W : Mat n) (v : Int) (r s : Fin n) :
    R P W v r s = v * sumInt n (fun u => W r u * P s u) +
      sumInt n (fun i => P s i * Q P W r i) := by
  unfold R Q
  simp only [Int.mul_add, sumInt_add]
  congr 1
  · rw [← sumInt_mul_left]
    apply sumInt_congr; intro u; ac_rfl
  · simp only [← sumInt_mul_left]
    rw [sumInt_swap]
    apply sumInt_congr; intro i
    apply sumInt_congr; intro u; ac_rfl

theorem localEnergy_eq {n : Nat} (P W : Mat n) (v : Int) (r : Fin n) :
    sumInt n (fun s => W r s * R P W v r s) =
      v * sumInt n (fun s => sumInt n (fun u => W r s * W r u * P s u)) +
      sumInt n (fun i => Q P W r i * Q P W r i) := by
  simp only [residual_eq, Int.mul_add, sumInt_add]
  congr 1
  · simp only [← sumInt_mul_left]
    apply sumInt_congr; intro s
    apply sumInt_congr; intro u; ac_rfl
  · simp only [← sumInt_mul_left]
    rw [sumInt_swap]
    apply sumInt_congr; intro i
    conv => rhs; lhs; unfold Q
    rw [← sumInt_mul_right]
    apply sumInt_congr; intro s; ac_rfl

theorem energy_le {n : Nat} (P W Z : Mat n) (v : Int) (hv : 0 ≤ v)
    (sym : ∀ r s, W r s = W s r)
    (sign : ∀ r s u, 0 ≤ W r s * W r u * P s u + W r s * W r u * Z s u) :
    energy P W ≤ inner P W v + v * triangles W Z := by
  have h := sumInt_mono (fun r => sumInt_mono (fun s => sumInt_mono (sign r s)))
  simp only [sumInt_zero, sumInt_add] at h
  have reindex : triangles W Z =
      sumInt n (fun r => sumInt n (fun s => sumInt n (fun u => W r s * W r u * Z s u))) := by
    unfold triangles
    rw [sumInt_swap]
    apply sumInt_congr; intro r
    apply sumInt_congr; intro s
    rw [sym s r]
  have h' := Int.mul_le_mul_of_nonneg_left h hv
  rw [Int.mul_zero, Int.mul_add] at h'
  unfold energy inner
  simp only [localEnergy_eq, sumInt_add, sumInt_mul_left, reindex]
  omega

theorem cross_eq {n : Nat} (P W : Mat n) (v : Int)
    (mask : ∀ r, W r r = 0 → ∀ s, W r s = 0) :
    outerError P W v = v * mass P W +
      sumInt n (fun r => sumInt n (fun i => active P W r i * Q P W r i)) := by
  have h : ∀ r i, P r i * Q P W r i = active P W r i * Q P W r i := by
    intro r i
    by_cases hz : W r r = 0
    · simp only [Q, mask r hz, Int.zero_mul, sumInt_zero, Int.mul_zero]
    · simp [active, hz]
  unfold outerError mass
  simp only [residual_eq, h, sumInt_add, sumInt_mul_left]

theorem int_pow_zero (x : Int) : x ^ (0 : Nat) = 1 := rfl

theorem int_pow_nonneg {x : Int} (hx : 0 ≤ x) : ∀ m : Nat, 0 ≤ x ^ m
  | 0 => by rw [int_pow_zero]; omega
  | m + 1 => by rw [Int.pow_succ]; exact Int.mul_nonneg (int_pow_nonneg hx m) hx

theorem int_pow_pos {x : Int} (hx : 0 < x) : ∀ m : Nat, 0 < x ^ m
  | 0 => by rw [int_pow_zero]; omega
  | m + 1 => by rw [Int.pow_succ]; exact Int.mul_pos (int_pow_pos hx m) hx

theorem int_pow_add (x : Int) (m : Nat) : ∀ n : Nat, x ^ (m + n) = x ^ m * x ^ n
  | 0 => by rw [Nat.add_zero, int_pow_zero, Int.mul_one]
  | n + 1 => by
    rw [show m + (n + 1) = (m + n) + 1 by omega, Int.pow_succ, Int.pow_succ, int_pow_add x m n]
    ac_rfl

/-! ## Part 2: Covering-Array Matrix & Cut Identities from Raw Arrays -/

section CoveringArray
variable {N v : Nat} (A : Fin N → Fin (v + 2) → Fin v)

def ind (p : Prop) [Decidable p] : Int := if p then 1 else 0

def B_arr (r : Fin N) (c : Fin (v + 2)) (a : Fin v) : Int := ind (A r c = a)
def m_arr (r s : Fin N) : Int := sumInt (v + 2) (fun c => ind (A r c = A s c))
def P_arr (r s : Fin N) : Int := m_arr A r s - 1 - (if r = s then (v : Int) else 0)
def freq (c : Fin (v + 2)) (a : Fin v) : Int := sumInt N (fun r => B_arr A r c a)
def exc (c : Fin (v + 2)) (a : Fin v) : Int := freq A c a - (v : Int)
def cell (c1 : Fin (v + 2)) (a1 : Fin v) (c2 : Fin (v + 2)) (a2 : Fin v) : Int :=
  sumInt N (fun r => B_arr A r c1 a1 * B_arr A r c2 a2)
def D_arr (c1 : Fin (v + 2)) (a1 : Fin v) (c2 : Fin (v + 2)) (a2 : Fin v) : Int :=
  if c1 = c2 then (if a1 = a2 then exc A c1 a1 else 0) else cell A c1 a1 c2 a2 - 1
def h_arr (r : Fin N) : Int := sumInt (v + 2) (fun c => exc A c (A r c))
def Y_arr (r : Fin N) (c2 : Fin (v + 2)) (a2 : Fin v) : Int :=
  sumInt (v + 2) (fun c1 => sumInt v (fun a1 => B_arr A r c1 a1 * D_arr A c1 a1 c2 a2))

theorem sum_B_sym (r : Fin N) (c : Fin (v + 2)) :
    sumInt v (fun a => B_arr A r c a) = 1 := by
  unfold B_arr ind
  exact sumInt_delta_sym (A r c) (fun _ => 1)

theorem sum_B_val (r : Fin N) (c : Fin (v + 2)) (f : Fin v → Int) :
    sumInt v (fun a => B_arr A r c a * f a) = f (A r c) := by
  unfold B_arr ind
  have h : (fun a => (if A r c = a then (1 : Int) else 0) * f a) =
      (fun a => if A r c = a then f a else 0) := by
    funext a; by_cases ha : A r c = a <;> simp [ha]
  rw [h]
  exact sumInt_delta_sym (A r c) f

theorem m_eq_BBt (r s : Fin N) :
    m_arr A r s = sumInt (v + 2) (fun c => sumInt v (fun a => B_arr A r c a * B_arr A s c a)) := by
  unfold m_arr
  apply sumInt_congr; intro c
  rw [sum_B_val]
  unfold B_arr ind
  by_cases h : A r c = A s c
  · simp [h]
  · have hs : A s c ≠ A r c := fun heq => h heq.symm
    simp [h, hs]

theorem sum_m_row (r : Fin N) :
    sumInt N (fun s => m_arr A r s) = ((v + 2 : Nat) : Int) * (v : Int) + h_arr A r := by
  unfold m_arr h_arr exc freq
  rw [sumInt_swap]
  have hcol : ∀ c, sumInt N (fun s => ind (A r c = A s c)) =
      (v : Int) + (sumInt N (fun s => B_arr A s c (A r c)) - (v : Int)) := by
    intro c
    have heq : sumInt N (fun s => ind (A r c = A s c)) =
        sumInt N (fun s => B_arr A s c (A r c)) := by
      apply sumInt_congr; intro s
      unfold B_arr ind
      by_cases h : A r c = A s c
      · simp [h]
      · have hs : A s c ≠ A r c := fun heq => h heq.symm
        simp [h, hs]
    omega
  rw [sumInt_congr hcol, sumInt_add, sumInt_const]

/-- Identity (1) middle: exact row sum of P = v - E + h_r, where E = N - v^2. -/
theorem row_sum_P (r : Fin N) :
    sumInt N (fun s => P_arr A r s) = (v : Int) - ((N : Int) - (v : Int) * (v : Int)) + h_arr A r := by
  unfold P_arr
  simp only [sumInt_sub, sum_m_row, sumInt_const, sumInt_delta_sym]
  have hk : ((v + 2 : Nat) : Int) = (v : Int) + 2 := by omega
  rw [hk, Int.add_mul]
  omega

/-- Gram identity B^t B = v I + D + J_cross. -/
theorem BtB_entry (c1 : Fin (v + 2)) (a1 : Fin v) (c2 : Fin (v + 2)) (a2 : Fin v) :
    cell A c1 a1 c2 a2 =
      (if c1 = c2 ∧ a1 = a2 then (v : Int) else 0) +
      D_arr A c1 a1 c2 a2 +
      (if c1 ≠ c2 then 1 else 0) := by
  unfold D_arr cell
  by_cases hc : c1 = c2
  · subst hc
    by_cases ha : a1 = a2
    · subst ha
      simp only [and_self, ↓reduceIte, ne_eq, not_true_eq_false, Int.add_zero]
      unfold exc freq
      have hsq : ∀ r, B_arr A r c1 a1 * B_arr A r c1 a1 = B_arr A r c1 a1 := by
        intro r; unfold B_arr ind; by_cases h : A r c1 = a1 <;> simp [h]
      rw [sumInt_congr hsq]; omega
    · simp only [ha, and_false, ↓reduceIte, ne_eq, not_true_eq_false, Int.add_zero]
      have h0 : ∀ r, B_arr A r c1 a1 * B_arr A r c1 a2 = 0 := by
        intro r; unfold B_arr ind
        by_cases h1 : A r c1 = a1
        · have h2 : A r c1 ≠ a2 := by rw [h1]; exact ha
          simp only [h1, h2, ↓reduceIte, Int.mul_zero]
          simp [ha]
        · simp [h1]
      rw [sumInt_congr h0, sumInt_zero]
  · simp [hc]

/-- m^2 = v * m + Y B^t + (v+2)(v+1) J. -/
theorem m_sq_entry (r s : Fin N) :
    sumInt N (fun u => m_arr A r u * m_arr A u s) =
      (v : Int) * m_arr A r s +
      sumInt (v + 2) (fun c2 => sumInt v (fun a2 => Y_arr A r c2 a2 * B_arr A s c2 a2)) +
      ((v + 2 : Nat) : Int) * ((v + 1 : Nat) : Int) := by
  -- Expand m_arr r u and m_arr u s via B_arr
  have hLHS : sumInt N (fun u => m_arr A r u * m_arr A u s) =
      sumInt (v + 2) (fun c1 => sumInt v (fun a1 =>
      sumInt (v + 2) (fun c2 => sumInt v (fun a2 =>
        B_arr A r c1 a1 * B_arr A s c2 a2 * cell A c1 a1 c2 a2)))) := by
    have step1 : ∀ u, m_arr A r u * m_arr A u s =
        sumInt (v + 2) (fun c1 => sumInt v (fun a1 =>
        sumInt (v + 2) (fun c2 => sumInt v (fun a2 =>
          B_arr A r c1 a1 * B_arr A s c2 a2 * (B_arr A u c1 a1 * B_arr A u c2 a2))))) := by
      intro u
      rw [m_eq_BBt A r u, m_eq_BBt A u s]
      rw [← sumInt_mul_right]
      apply sumInt_congr; intro c1
      rw [← sumInt_mul_right]
      apply sumInt_congr; intro a1
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro c2
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro a2
      ac_rfl
    rw [sumInt_congr step1]
    rw [sumInt_swap]
    apply sumInt_congr; intro c1
    rw [sumInt_swap]
    apply sumInt_congr; intro a1
    rw [sumInt_swap]
    apply sumInt_congr; intro c2
    rw [sumInt_swap]
    apply sumInt_congr; intro a2
    rw [sumInt_mul_left]
    rfl
  rw [hLHS]
  -- Substitute BtB_entry and split into 3 sums
  have hsplit : ∀ c1 a1 c2 a2,
      B_arr A r c1 a1 * B_arr A s c2 a2 * cell A c1 a1 c2 a2 =
        (B_arr A r c1 a1 * B_arr A s c2 a2 * (if c1 = c2 ∧ a1 = a2 then (v : Int) else 0)) +
        (B_arr A r c1 a1 * B_arr A s c2 a2 * D_arr A c1 a1 c2 a2) +
        (B_arr A r c1 a1 * B_arr A s c2 a2 * (if c1 ≠ c2 then 1 else 0)) := by
    intro c1 a1 c2 a2
    rw [BtB_entry A c1 a1 c2 a2, Int.mul_add, Int.mul_add]
  rw [sumInt_congr (fun c1 => sumInt_congr (fun a1 => sumInt_congr (fun c2 => sumInt_congr (fun a2 => hsplit c1 a1 c2 a2))))]
  simp only [sumInt_add]
  -- Term 1 = v * m_arr A r s
  have hT1 : sumInt (v + 2) (fun c1 => sumInt v (fun a1 =>
      sumInt (v + 2) (fun c2 => sumInt v (fun a2 =>
        B_arr A r c1 a1 * B_arr A s c2 a2 * (if c1 = c2 ∧ a1 = a2 then (v : Int) else 0))))) =
      (v : Int) * m_arr A r s := by
    rw [m_eq_BBt A r s, ← sumInt_mul_left]
    apply sumInt_congr; intro c1
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro a1
    have hc : ∀ c2, sumInt v (fun a2 => B_arr A r c1 a1 * B_arr A s c2 a2 *
        (if c1 = c2 ∧ a1 = a2 then (v : Int) else 0)) =
        if c1 = c2 then (v : Int) * (B_arr A r c1 a1 * B_arr A s c1 a1) else 0 := by
      intro c2
      by_cases hcc : c1 = c2
      · subst hcc
        simp only [true_and, ↓reduceIte]
        have ha : (fun a2 => B_arr A r c1 a1 * B_arr A s c1 a2 * (if a1 = a2 then (v : Int) else 0)) =
            (fun a2 => if a1 = a2 then (v : Int) * (B_arr A r c1 a1 * B_arr A s c1 a2) else 0) := by
          funext a2; by_cases haa : a1 = a2
          · subst haa; simp; ac_rfl
          · simp [haa]
        rw [ha, sumInt_delta_sym]
      · simp [hcc, sumInt_zero]
    rw [sumInt_congr hc, sumInt_delta_sym]
  -- Term 2 = Y B^t
  have hT2 : sumInt (v + 2) (fun c1 => sumInt v (fun a1 =>
      sumInt (v + 2) (fun c2 => sumInt v (fun a2 =>
        B_arr A r c1 a1 * B_arr A s c2 a2 * D_arr A c1 a1 c2 a2)))) =
      sumInt (v + 2) (fun c2 => sumInt v (fun a2 => Y_arr A r c2 a2 * B_arr A s c2 a2)) := by
    unfold Y_arr
    -- Move c2, a2 outside
    have hsw : ∀ c1, sumInt v (fun a1 => sumInt (v + 2) (fun c2 => sumInt v (fun a2 =>
        B_arr A r c1 a1 * B_arr A s c2 a2 * D_arr A c1 a1 c2 a2))) =
        sumInt (v + 2) (fun c2 => sumInt v (fun a2 => sumInt v (fun a1 =>
        B_arr A r c1 a1 * B_arr A s c2 a2 * D_arr A c1 a1 c2 a2))) := by
      intro c1
      rw [sumInt_swap]
      apply sumInt_congr; intro c2
      rw [sumInt_swap]
    rw [sumInt_congr hsw, sumInt_swap]
    apply sumInt_congr; intro c2
    rw [sumInt_swap]
    apply sumInt_congr; intro a2
    rw [← sumInt_mul_right]
    apply sumInt_congr; intro c1
    rw [← sumInt_mul_right]
    apply sumInt_congr; intro a1
    ac_rfl
  -- Term 3 = (v+2)(v+1)
  have hT3 : sumInt (v + 2) (fun c1 => sumInt v (fun a1 =>
      sumInt (v + 2) (fun c2 => sumInt v (fun a2 =>
        B_arr A r c1 a1 * B_arr A s c2 a2 * (if c1 ≠ c2 then 1 else 0))))) =
      ((v + 2 : Nat) : Int) * ((v + 1 : Nat) : Int) := by
    have hstep : ∀ c1 a1 c2,
        sumInt v (fun a2 => B_arr A r c1 a1 * B_arr A s c2 a2 * (if c1 ≠ c2 then 1 else 0)) =
        B_arr A r c1 a1 * (if c1 ≠ c2 then 1 else 0) := by
      intro c1 a1 c2
      have hf : (fun a2 => B_arr A r c1 a1 * B_arr A s c2 a2 * (if c1 ≠ c2 then 1 else 0)) =
          (fun a2 => B_arr A s c2 a2 * (B_arr A r c1 a1 * (if c1 ≠ c2 then 1 else 0))) := by
        funext a2; ac_rfl
      rw [hf, sumInt_mul_right, sum_B_sym, Int.one_mul]
    rw [sumInt_congr (fun c1 => sumInt_congr (fun a1 => sumInt_congr (hstep c1 a1)))]
    have hstep2 : ∀ c1 a1,
        sumInt (v + 2) (fun c2 => B_arr A r c1 a1 * (if c1 ≠ c2 then 1 else 0)) =
        B_arr A r c1 a1 * ((v + 1 : Nat) : Int) := by
      intro c1 a1
      rw [sumInt_mul_left]
      congr 1
      have hne : ∀ c2 : Fin (v + 2), (if c1 ≠ c2 then (1 : Int) else 0) = 1 - (if c1 = c2 then 1 else 0) := by
        intro c2; by_cases h : c1 = c2 <;> simp [h]
      rw [sumInt_congr hne, sumInt_sub, sumInt_const, sumInt_delta_sym]
      omega
    rw [sumInt_congr (fun c1 => sumInt_congr (hstep2 c1))]
    have hstep3 : ∀ c1, sumInt v (fun a1 => B_arr A r c1 a1 * ((v + 1 : Nat) : Int)) =
        ((v + 1 : Nat) : Int) := by
      intro c1
      rw [sumInt_mul_right, sum_B_sym, Int.one_mul]
    rw [sumInt_congr hstep3, sumInt_const]
  rw [hT1, hT2, hT3]

/-- Crucial full matrix identity (2) in Proof.md, proved directly from raw covering array A. -/
theorem matrix_identity_2 (r s : Fin N) :
    (v : Int) * P_arr A r s + sumInt N (fun u => P_arr A r u * P_arr A u s) =
      sumInt (v + 2) (fun c => sumInt v (fun a => Y_arr A r c a * B_arr A s c a)) +
      (2 + ((N : Int) - (v : Int) * (v : Int)) - h_arr A r - h_arr A s) := by
  have hexp : ∀ u, P_arr A r u * P_arr A u s =
      m_arr A r u * m_arr A u s - m_arr A r u - m_arr A u s + 1
      - (if r = u then (v : Int) * (m_arr A u s - 1) else 0)
      - (if u = s then (v : Int) * (m_arr A r u - 1) else 0)
      + (if r = u then (if u = s then (v : Int) * (v : Int) else 0) else 0) := by
    intro u
    unfold P_arr
    by_cases hru : r = u <;> by_cases hus : u = s
    · subst hru; subst hus
      simp only [↓reduceIte]
      rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      simp only [Int.one_mul, Int.mul_one, Int.mul_sub]
      have c1 : m_arr A r r * (v : Int) = (v : Int) * m_arr A r r := Int.mul_comm _ _
      omega
    · subst hru
      simp only [hus, ↓reduceIte]
      rw [Int.sub_mul, Int.sub_mul, Int.mul_sub]
      simp only [Int.one_mul, Int.mul_one, Int.mul_sub]
      omega
    · subst hus
      simp only [hru, ↓reduceIte]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.sub_mul]
      simp only [Int.one_mul, Int.mul_one, Int.mul_sub, Int.sub_mul]
      have c1 : m_arr A r u * (v : Int) = (v : Int) * m_arr A r u := Int.mul_comm _ _
      omega
    · simp only [hru, hus, ↓reduceIte]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      simp only [Int.one_mul, Int.mul_one, Int.sub_mul]
      omega
  rw [sumInt_congr hexp]
  simp only [sumInt_add, sumInt_sub, sumInt_const, sumInt_delta_sym, sumInt_delta]
  have hmsym : sumInt N (fun u => m_arr A u s) = sumInt N (fun u => m_arr A s u) := by
    apply sumInt_congr; intro u
    unfold m_arr
    apply sumInt_congr; intro c
    unfold ind
    by_cases h : A u c = A s c
    · simp [h]
    · have hs : A s c ≠ A u c := fun heq => h heq.symm
      simp [h, hs]
  rw [hmsym, m_sq_entry, sum_m_row, sum_m_row]
  unfold P_arr
  have h1 : ((v + 2 : Nat) : Int) = (v : Int) + 2 := by omega
  have h2 : ((v + 1 : Nat) : Int) = (v : Int) + 1 := by omega
  rw [h1, h2]
  have hp1 : ((v : Int) + 2) * ((v : Int) + 1) = (v : Int) * (v : Int) + 3 * (v : Int) + 2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have hp2 : ((v : Int) + 2) * (v : Int) = (v : Int) * (v : Int) + 2 * (v : Int) := by
    rw [Int.add_mul]
  rw [hp1, hp2]
  by_cases hrs : r = s
  · subst hrs
    simp only [↓reduceIte, Int.mul_sub, Int.mul_one]
    omega
  · simp only [hrs, ↓reduceIte, Int.sub_zero, Int.add_zero, Int.mul_sub, Int.mul_one]
    omega

/-- PSD subset lower bound (Section 4): for ANY subset F of rows, ∑_{F^2} P ≥ -v * |F|. -/
theorem psd_subset_lower_bound (F : Fin N → Int)
    (hF : ∀ r, F r = 0 ∨ F r = 1) :
    -(v : Int) * sumInt N F ≤ sumInt N (fun r => sumInt N (fun s => F r * F s * P_arr A r s)) := by
  by_cases hv0 : v = 0
  · subst hv0
    -- For v = 0, Fin 0 is empty, so N = 0 or F = 0; actually A : Fin N → Fin 2 → Fin 0 forces N = 0.
    have hN0 : Fin N → False := fun r => Fin.elim0 (A r ⟨0, by omega⟩)
    have h0 : sumInt N F = 0 := sumInt_eq_zero (fun r => False.elim (hN0 r))
    have h1 : sumInt N (fun r => sumInt N (fun s => F r * F s * P_arr A r s)) = 0 :=
      sumInt_eq_zero (fun r => False.elim (hN0 r))
    rw [h0, h1]; omega
  · have hvpos : 0 < (v : Int) := by omega
    -- Compute ∑_{F^2} m_arr = ∑_c ∑_a (∑_r F r * B r c a)^2
    have hm_eq' : sumInt N (fun r => sumInt N (fun s => F r * F s * m_arr A r s)) =
        sumInt (v + 2) (fun c => sumInt v (fun a =>
          sumInt N (fun r => F r * B_arr A r c a) * sumInt N (fun r => F r * B_arr A r c a))) := by
      have step1 : ∀ r, sumInt N (fun s => F r * F s * m_arr A r s) =
          sumInt (v + 2) (fun c => sumInt v (fun a =>
            (F r * B_arr A r c a) * sumInt N (fun s => F s * B_arr A s c a))) := by
        intro r
        have hinner : ∀ s, F r * F s * m_arr A r s =
            sumInt (v + 2) (fun c => sumInt v (fun a =>
              (F r * B_arr A r c a) * (F s * B_arr A s c a))) := by
          intro s
          rw [m_eq_BBt A r s, ← sumInt_mul_left]
          apply sumInt_congr; intro c
          rw [← sumInt_mul_left]
          apply sumInt_congr; intro a; ac_rfl
        rw [sumInt_congr hinner, sumInt_swap]
        apply sumInt_congr; intro c
        rw [sumInt_swap]
        apply sumInt_congr; intro a
        rw [sumInt_mul_left]
      rw [sumInt_congr step1, sumInt_swap]
      apply sumInt_congr; intro c
      rw [sumInt_swap]
      apply sumInt_congr; intro a
      rw [sumInt_mul_right]
    -- Per-column Cauchy: v * ∑_a f_{c,a}^2 ≥ |F|^2
    have hcol_cauchy : ∀ c, sumInt N F * sumInt N F ≤
        (v : Int) * sumInt v (fun a =>
          sumInt N (fun r => F r * B_arr A r c a) * sumInt N (fun r => F r * B_arr A r c a)) := by
      intro c
      have hsum : sumInt v (fun a => sumInt N (fun r => F r * B_arr A r c a)) = sumInt N F := by
        rw [sumInt_swap]
        apply sumInt_congr; intro r
        rw [sumInt_mul_left, sum_B_sym, Int.mul_one]
      rw [← hsum]
      exact cauchy_int v (fun a => sumInt N (fun r => F r * B_arr A r c a))
    have htot := sumInt_mono hcol_cauchy
    rw [sumInt_const, sumInt_mul_left, ← hm_eq'] at htot
    -- Expand ∑_{F^2} P_arr
    have hPexp : sumInt N (fun r => sumInt N (fun s => F r * F s * P_arr A r s)) =
        sumInt N (fun r => sumInt N (fun s => F r * F s * m_arr A r s)) -
        sumInt N F * sumInt N F - (v : Int) * sumInt N F := by
      have h1 : ∀ r s, F r * F s * P_arr A r s =
          F r * F s * m_arr A r s - F r * F s - (if r = s then (v : Int) * F r else 0) := by
        intro r s
        unfold P_arr
        have hFsq : F r * F r = F r := by
          rcases hF r with h | h <;> simp [h]
        by_cases hrs : r = s
        · subst hrs
          rw [Int.mul_sub, Int.mul_sub, Int.mul_one, hFsq]
          simp only [↓reduceIte]
          have hc : F r * (v : Int) = (v : Int) * F r := Int.mul_comm _ _
          omega
        · simp only [hrs, ↓reduceIte, Int.sub_zero, Int.mul_sub, Int.mul_one]
      rw [sumInt_congr (fun r => sumInt_congr (h1 r))]
      simp only [sumInt_sub, sumInt_delta_sym]
      have hFF : sumInt N (fun r => sumInt N (fun s => F r * F s)) = sumInt N F * sumInt N F := by
        have h : ∀ r, sumInt N (fun s => F r * F s) = F r * sumInt N F := fun r => sumInt_mul_left _ _
        rw [sumInt_congr h, sumInt_mul_right]
      rw [hFF, sumInt_mul_left]
    -- Now multiply by v > 0
    have hscaled : (v : Int) * (-(v : Int) * sumInt N F) ≤
        (v : Int) * sumInt N (fun r => sumInt N (fun s => F r * F s * P_arr A r s)) := by
      rw [hPexp, Int.mul_sub, Int.mul_sub]
      have hF2 : 0 ≤ sumInt N F * sumInt N F := int_sq_nonneg _
      have hk : ((v + 2 : Nat) : Int) = (v : Int) + 2 := by omega
      rw [hk, Int.add_mul] at htot
      have hneg : (v : Int) * (-(v : Int) * sumInt N F) = -((v : Int) * ((v : Int) * sumInt N F)) := by
        rw [Int.neg_mul, Int.mul_neg]
      omega
    exact Int.le_of_mul_le_mul_left hscaled hvpos

/-- Exact inclusion-exclusion identity for ∑_{G^2} P (Section 4). -/
theorem cut_identity_G_F (F : Fin N → Int) :
    let G := fun r => 1 - F r
    sumInt N (fun r => sumInt N (fun s => G r * G s * P_arr A r s)) =
      sumInt N (fun r => G r * sumInt N (fun s => P_arr A r s)) -
      sumInt N (fun r => F r * sumInt N (fun s => P_arr A r s)) +
      sumInt N (fun r => sumInt N (fun s => F r * F s * P_arr A r s)) := by
  intro G
  have hPsym : ∀ r s, P_arr A r s = P_arr A s r := by
    intro r s
    unfold P_arr m_arr
    have hm : sumInt (v + 2) (fun c => ind (A r c = A s c)) =
        sumInt (v + 2) (fun c => ind (A s c = A r c)) := by
      apply sumInt_congr; intro c; unfold ind
      by_cases h : A r c = A s c
      · simp [h]
      · have hs : A s c ≠ A r c := fun heq => h heq.symm
        simp [h, hs]
    by_cases hrs : r = s
    · subst hrs; simp
    · have hsr : s ≠ r := fun h => hrs h.symm
      simp [hrs, hsr, hm]
  have hFG : sumInt N (fun r => sumInt N (fun s => F r * G s * P_arr A r s)) =
      sumInt N (fun r => sumInt N (fun s => G r * F s * P_arr A r s)) := by
    rw [sumInt_swap]
    apply sumInt_congr; intro r
    apply sumInt_congr; intro s
    rw [hPsym s r]; ac_rfl
  have h1 : ∀ r, G r * sumInt N (fun s => P_arr A r s) =
      sumInt N (fun s => G r * G s * P_arr A r s) +
      sumInt N (fun s => G r * F s * P_arr A r s) := by
    intro r
    rw [← sumInt_mul_left, ← sumInt_add]
    apply sumInt_congr; intro s
    have hGF : G s + F s = 1 := by simp [G]
    have h : G r * (G s + F s) * P_arr A r s =
        G r * G s * P_arr A r s + G r * F s * P_arr A r s := by
      rw [Int.mul_add, Int.add_mul]
    rw [hGF, Int.mul_one] at h
    exact h
  have h1tot : sumInt N (fun r => G r * sumInt N (fun s => P_arr A r s)) =
      sumInt N (fun r => sumInt N (fun s => G r * G s * P_arr A r s)) +
      sumInt N (fun r => sumInt N (fun s => G r * F s * P_arr A r s)) := by
    rw [sumInt_congr h1, sumInt_add]
  have h2 : ∀ r, F r * sumInt N (fun s => P_arr A r s) =
      sumInt N (fun s => F r * G s * P_arr A r s) +
      sumInt N (fun s => F r * F s * P_arr A r s) := by
    intro r
    rw [← sumInt_mul_left, ← sumInt_add]
    apply sumInt_congr; intro s
    have hGF : G s + F s = 1 := by simp [G]
    have h : F r * (G s + F s) * P_arr A r s =
        F r * G s * P_arr A r s + F r * F s * P_arr A r s := by
      rw [Int.mul_add, Int.add_mul]
    rw [hGF, Int.mul_one] at h
    exact h
  have h2tot : sumInt N (fun r => F r * sumInt N (fun s => P_arr A r s)) =
      sumInt N (fun r => sumInt N (fun s => F r * G s * P_arr A r s)) +
      sumInt N (fun r => sumInt N (fun s => F r * F s * P_arr A r s)) := by
    rw [sumInt_congr h2, sumInt_add]
  omega

/-- Light-block ordered-pair identity from Section 1 of Proof.md. -/
theorem light_block_identity (light : Fin (v + 2) → Fin v → Bool) (r : Fin N) :
    let j_arr := fun s => sumInt (v + 2) (fun c => if light c (A r c) then 0 else ind (A r c = A s c))
    sumInt N (fun s => if s = r then 0 else (m_arr A r s - j_arr s) * (m_arr A r s - 1)) =
      sumInt (v + 2) (fun c1 => if light c1 (A r c1) then
        sumInt (v + 2) (fun c2 => if c2 = c1 then 0 else
          cell A c1 (A r c1) c2 (A r c2) - 1) else 0) := by
  intro j_arr
  -- Note m_arr r s - j_arr s = ∑_{c1} [light c1 (A r c1)] * [A r c1 = A s c1]
  have hdiff : ∀ s, m_arr A r s - j_arr s =
      sumInt (v + 2) (fun c1 => if light c1 (A r c1) then ind (A r c1 = A s c1) else 0) := by
    intro s
    unfold m_arr
    simp only [j_arr, ← sumInt_sub]
    apply sumInt_congr; intro c1
    cases light c1 (A r c1) <;> simp
  -- For any s ≠ r, (m - j)(m - 1) = ∑_{c1 light} ∑_{c2 ≠ c1} [A r c1 = A s c1] * [A r c2 = A s c2]
  have hpair : ∀ s, (m_arr A r s - j_arr s) * (m_arr A r s - 1) =
      sumInt (v + 2) (fun c1 => if light c1 (A r c1) then
        sumInt (v + 2) (fun c2 => if c2 = c1 then 0 else ind (A r c1 = A s c1) * ind (A r c2 = A s c2)) else 0) := by
    intro s
    rw [hdiff s, ← sumInt_mul_right]
    apply sumInt_congr; intro c1
    cases light c1 (A r c1)
    · simp
    · simp only [↓reduceIte]
      by_cases h1 : A r c1 = A s c1
      · have hind1 : ind (A r c1 = A s c1) = 1 := by simp [ind, h1]
        rw [hind1, Int.one_mul]
        -- m_arr A r s - 1 = ∑_{c2 ≠ c1} ind (A r c2 = A s c2)
        have hm1 : m_arr A r s =
            sumInt (v + 2) (fun c2 => (if c2 = c1 then 1 else 0) +
              (if c2 = c1 then 0 else ind (A r c2 = A s c2))) := by
          unfold m_arr
          apply sumInt_congr; intro c2
          by_cases hc : c2 = c1
          · subst hc; simp [hind1]
          · simp [hc]
        rw [hm1, sumInt_add, sumInt_delta]
        have heq : (fun c2 => if c2 = c1 then (0 : Int) else 1 * ind (A r c2 = A s c2)) =
            (fun c2 => if c2 = c1 then 0 else ind (A r c2 = A s c2)) := by
          funext c2; by_cases hc : c2 = c1 <;> simp [hc]
        rw [heq]; omega
      · have hind0 : ind (A r c1 = A s c1) = 0 := by simp [ind, h1]
        rw [hind0, Int.zero_mul]
        exact (sumInt_eq_zero (fun c2 => by by_cases hc : c2 = c1 <;> simp [hc])).symm
  have hterm : ∀ s, (if s = r then 0 else (m_arr A r s - j_arr s) * (m_arr A r s - 1)) =
      sumInt (v + 2) (fun c1 => if light c1 (A r c1) then
        sumInt (v + 2) (fun c2 => if c2 = c1 then 0 else
          if s = r then 0 else ind (A r c1 = A s c1) * ind (A r c2 = A s c2)) else 0) := by
    intro s
    by_cases hsr : s = r
    · simp only [hsr, ↓reduceIte]
      exact (sumInt_eq_zero (fun c1 => by
        cases light c1 (A r c1)
        · simp
        · simp only [↓reduceIte]
          exact sumInt_eq_zero (fun c2 => by by_cases hc : c2 = c1 <;> simp [hc]))).symm
    · simp only [hsr, ↓reduceIte]
      exact hpair s
  rw [sumInt_congr hterm, sumInt_swap]
  apply sumInt_congr; intro c1
  cases light c1 (A r c1)
  · simp [sumInt_zero]
  · simp only [↓reduceIte]
    rw [sumInt_swap]
    apply sumInt_congr; intro c2
    by_cases hc : c2 = c1
    · simp [hc, sumInt_zero]
    · simp only [hc, ↓reduceIte]
      -- ∑_{s ≠ r} [A r c1 = A s c1] [A r c2 = A s c2] = cell c1 (A r c1) c2 (A r c2) - 1
      unfold cell
      have hcell : sumInt N (fun s => B_arr A s c1 (A r c1) * B_arr A s c2 (A r c2)) =
          sumInt N (fun s => (if s = r then 1 else 0) +
            (if s = r then 0 else ind (A r c1 = A s c1) * ind (A r c2 = A s c2))) := by
        apply sumInt_congr; intro s
        unfold B_arr ind
        by_cases hsr : s = r
        · subst hsr; simp
        · simp only [hsr, ↓reduceIte, Int.zero_add]
          have s1 : (if A s c1 = A r c1 then (1 : Int) else 0) = if A r c1 = A s c1 then 1 else 0 := by
            by_cases h : A r c1 = A s c1
            · simp [h]
            · have hs : A s c1 ≠ A r c1 := fun heq => h heq.symm; simp [h, hs]
          have s2 : (if A s c2 = A r c2 then (1 : Int) else 0) = if A r c2 = A s c2 then 1 else 0 := by
            by_cases h : A r c2 = A s c2
            · simp [h]
            · have hs : A s c2 ≠ A r c2 := fun heq => h heq.symm; simp [h, hs]
          rw [s1, s2]
      rw [hcell, sumInt_add, sumInt_delta]
      omega

end CoveringArray

/-! ## Part 3: Degree squares and intersections -/

section IncidenceCauchy
variable {t B : Nat} (M : Fin t → Fin B → Int)

def d_inc (x : Fin B) : Int := sumInt t (fun r => M r x)
def c_inc (x y : Fin B) : Int := sumInt t (fun r => M r x * M r y)
def j_inc (r s : Fin t) : Int := sumInt B (fun x => M r x * M s x)
def U2_inc : Int := sumInt B (fun x => d_inc M x * d_inc M x)
theorem U2_eq_sum_j : U2_inc M = sumInt t (fun r => sumInt t (fun s => j_inc M r s)) := by
  unfold U2_inc d_inc j_inc
  have h1 : ∀ x, sumInt t (fun r => M r x) * sumInt t (fun s => M s x) =
      sumInt t (fun r => sumInt t (fun s => M r x * M s x)) := by
    intro x
    rw [← sumInt_mul_right]
    apply sumInt_congr; intro r
    rw [sumInt_mul_left]
  rw [sumInt_congr h1, sumInt_swap]
  apply sumInt_congr; intro r
  rw [sumInt_swap]

end IncidenceCauchy

end DivCounting
