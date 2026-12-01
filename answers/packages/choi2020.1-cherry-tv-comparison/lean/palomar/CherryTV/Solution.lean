import Mathlib

noncomputable section

namespace CherryTVChallenge

open scoped BigOperators

abbrev Mass := ℕ → ℝ

def point (j : ℕ) : Mass := fun k => if k = j then 1 else 0

def shift (p : Mass) : Mass
  | 0 => 0
  | k + 1 => p k

def birth (n d : ℝ) (p : Mass) : Mass :=
  fun k => (n - 2 * ((k : ℝ) + 1)) / d * p k

def stay (n d : ℝ) (p : Mass) : Mass :=
  fun k => (1 - (n - 2 * ((k : ℝ) + 1)) / d) * p k

def advance (n d : ℝ) (p : Mass) : Mass :=
  fun k => stay n d p k + shift (birth n d p) k

def mass (N : ℕ) (p : Mass) : ℝ := ∑ k ∈ Finset.range (N + 1), p k

def mean (N : ℕ) (p : Mass) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * p k

def tv (N : ℕ) (p q : Mass) : ℝ :=
  (∑ k ∈ Finset.range (N + 1), |p k - q k|) / 2

def Supported (n : ℕ) (p : Mass) : Prop :=
  ∀ k, n < 2 * (k + 1) → p k = 0

def IsLaw (n : ℕ) (p : Mass) : Prop :=
  (∀ k, 0 ≤ p k) ∧ Supported n p ∧ mass n p = 1

def rootY : ℕ → Mass
  | 0 => point 0
  | t + 1 => advance (t + 2) (t + 2) (rootY t)

def unrootY : ℕ → Mass
  | 0 => point 1
  | t + 1 => advance (t + 4) (t + 4) (unrootY t)

def rootP : ℕ → Mass
  | 0 => point 0
  | t + 1 => advance (t + 2) (2 * (t + 2) - 1) (rootP t)

def unrootP : ℕ → Mass
  | 0 => point 1
  | t + 1 => advance (t + 4) (2 * (t + 4) - 3) (unrootP t)

def yBound (t : ℕ) : ℝ := 4 / (((t : ℝ) + 3) * (t + 2))

def pBound (t : ℕ) : ℝ :=
  2 * ((t : ℝ) + 4) * (t + 3) /
    ((2 * t + 3) * (2 * t + 5) * (t + 2))

def yDistance (t : ℕ) : ℝ := tv (t + 4) (rootY (t + 2)) (unrootY t)

def pDistance (t : ℕ) : ℝ := tv (t + 4) (rootP (t + 2)) (unrootP t)

lemma mass_succ (N : ℕ) (p : Mass) : mass (N + 1) p = mass N p + p (N + 1) := by
  simp [mass, Finset.sum_range_succ]

lemma mass_shift (N : ℕ) (p : Mass) : mass (N + 1) (shift p) = mass N p := by
  simp only [mass, Finset.sum_range_succ', shift, zero_add, add_zero]

lemma support_zero {n : ℕ} {p : Mass} (hp : Supported n p) {k : ℕ}
    (hk : n < k) : p k = 0 := hp k (by omega)

lemma mass_extend {n N : ℕ} {p : Mass} (hp : Supported n p) (hN : n ≤ N) :
    mass N p = mass n p := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show n + (j + 1) = (n + j) + 1 by omega, mass_succ, ih (by omega),
      support_zero hp (by omega), add_zero]

lemma mean_extend {n N : ℕ} {p : Mass} (hp : Supported n p) (hN : n ≤ N) :
    mean N p = mean n p := by
  have hs : Supported n (fun k => ((k : ℝ) + 1) * p k) := by
    intro k hk
    simp [hp k hk]
  exact mass_extend hs hN

lemma advance_support {n : ℕ} {d : ℝ} {p : Mass} (hp : Supported n p) :
    Supported (n + 1) (advance n d p) := by
  intro k hk
  cases k with
  | zero => simp [advance, stay, birth, shift, hp 0 (by omega)]
  | succ k =>
    have hk1 : p (k + 1) = 0 := hp (k + 1) (by omega)
    by_cases hk0 : n < 2 * (k + 1)
    · simp [advance, stay, birth, shift, hk1, hp k hk0]
    · have hn : n = 2 * (k + 1) := by omega
      have he : (n : ℝ) - 2 * ((k : ℝ) + 1) = 0 := by exact_mod_cast (show (n : ℤ) - 2 * ((k : ℤ) + 1) = 0 by omega)
      simp [advance, stay, birth, shift, hk1, he]

lemma advance_nonneg {n : ℕ} {d : ℝ} {p : Mass}
    (hn : 0 < n) (hd : (n : ℝ) ≤ d) (hp : IsLaw n p) :
    ∀ k, 0 ≤ advance n d p k := by
  have hd0 : 0 < d := lt_of_lt_of_le (by exact_mod_cast hn) hd
  have hb : ∀ k, 0 ≤ birth n d p k := by
    intro k
    by_cases h : n < 2 * (k + 1)
    · simp [birth, hp.2.1 k h]
    · apply mul_nonneg _ (hp.1 k)
      apply div_nonneg _ hd0.le
      have : 2 * ((k : ℝ) + 1) ≤ n := by exact_mod_cast (Nat.le_of_not_gt h)
      linarith
  have hs : ∀ k, 0 ≤ stay n d p k := by
    intro k
    apply mul_nonneg _ (hp.1 k)
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg (α := ℝ) k
    have h : ((n : ℝ) - 2 * ((k : ℝ) + 1)) / d ≤ 1 := by
      apply (div_le_one hd0).2
      linarith
    linarith
  intro k
  cases k with
  | zero => simpa [advance, shift] using hs 0
  | succ k => exact add_nonneg (hs (k + 1)) (hb k)

lemma advance_mass {n : ℕ} {d : ℝ} {p : Mass} (hp : Supported n p) :
    mass (n + 1) (advance n d p) = mass n p := by
  have hz : stay n d p (n + 1) = 0 := by
    simp [stay, support_zero hp (by omega : n < n + 1)]
  calc
    mass (n + 1) (advance n d p) =
        mass (n + 1) (stay n d p) + mass (n + 1) (shift (birth n d p)) := by
          simp [mass, advance, Finset.sum_add_distrib]
    _ = mass n (stay n d p) + mass n (birth n d p) := by
          rw [mass_succ, hz, add_zero, mass_shift]
    _ = mass n p := by
          simp only [mass, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k _
          dsimp [stay, birth]
          ring

theorem advance_law {n : ℕ} {d : ℝ} {p : Mass}
    (hn : 0 < n) (hd : (n : ℝ) ≤ d) (hp : IsLaw n p) :
    IsLaw (n + 1) (advance n d p) := by
  exact ⟨advance_nonneg hn hd hp, advance_support hp.2.1,
    (advance_mass hp.2.1).trans hp.2.2⟩

lemma point0_law : IsLaw 2 (point 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k; dsimp [point]; split_ifs <;> norm_num
  · intro k hk
    have h : k ≠ 0 := by omega
    simp [point, h]
  · norm_num [mass, point, Finset.sum_range_succ]

lemma point1_law : IsLaw 4 (point 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k; dsimp [point]; split_ifs <;> norm_num
  · intro k hk
    have h : k ≠ 1 := by omega
    simp [point, h]
  · norm_num [mass, point, Finset.sum_range_succ]

theorem rootY_law (t : ℕ) : IsLaw (t + 2) (rootY t) := by
  induction t with
  | zero => exact point0_law
  | succ t ih =>
    simpa [rootY, Nat.add_assoc] using advance_law (by omega : 0 < t + 2) le_rfl ih

theorem unrootY_law (t : ℕ) : IsLaw (t + 4) (unrootY t) := by
  induction t with
  | zero => exact point1_law
  | succ t ih =>
    simpa [unrootY, Nat.add_assoc] using advance_law (by omega : 0 < t + 4) le_rfl ih

theorem rootP_law (t : ℕ) : IsLaw (t + 2) (rootP t) := by
  induction t with
  | zero => exact point0_law
  | succ t ih =>
    have hd : ((t + 2 : ℕ) : ℝ) ≤ 2 * ((t : ℝ) + 2) - 1 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) t]
    simpa [rootP, Nat.add_assoc] using advance_law (by omega : 0 < t + 2) hd ih

theorem unrootP_law (t : ℕ) : IsLaw (t + 4) (unrootP t) := by
  induction t with
  | zero => exact point1_law
  | succ t ih =>
    have hd : ((t + 4 : ℕ) : ℝ) ≤ 2 * ((t : ℝ) + 4) - 3 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) t]
    simpa [unrootP, Nat.add_assoc] using advance_law (by omega : 0 < t + 4) hd ih

lemma advance_sub (n d : ℝ) (p q : Mass) (k : ℕ) :
    advance n d (fun j => p j - q j) k = advance n d p k - advance n d q k := by
  cases k <;> simp [advance, birth, stay, shift] <;> ring

lemma advance_scale (n d a : ℝ) (p : Mass) (k : ℕ) :
    advance n d (fun j => a * p j) k = a * advance n d p k := by
  cases k <;> simp [advance, birth, stay, shift] <;> ring

lemma advance_gradient (n : ℝ) (hn : n ≠ 0) (hn2 : n + 2 ≠ 0)
    (p : Mass) (k : ℕ) :
    advance (n + 2) (n + 2) (fun j => shift p j - p j) k =
      n / (n + 2) * (shift (advance n n p) k - advance n n p k) := by
  rcases k with _ | k
  · simp [advance, birth, stay, shift]
    field_simp
    <;> ring
  · rcases k with _ | k
    · simp [advance, birth, stay, shift]
      field_simp
      <;> ring
    · simp [advance, birth, stay, shift, Nat.cast_add, Nat.cast_one]
      field_simp
      <;> ring

lemma yBound_pos (t : ℕ) : 0 < yBound t := by unfold yBound; positivity

lemma yBound_step (t : ℕ) :
    yBound t * (((t : ℝ) + 2) / (t + 4)) = yBound (t + 1) := by
  unfold yBound
  push_cast
  have h2 : (t : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (t : ℝ) + 3 ≠ 0 := by positivity
  have h4 : (t : ℝ) + 4 ≠ 0 := by positivity
  field_simp
  <;> ring

/-- An exact signed-distribution identity, at every order and every count. -/
theorem gradient_identity (t k : ℕ) :
    unrootY t k - rootY (t + 2) k =
      yBound t * (shift (rootY t) k - rootY t k) := by
  induction t generalizing k with
  | zero =>
    rcases k with _ | k
    · norm_num [unrootY, rootY, advance, birth, stay, shift, point, yBound]
    · rcases k with _ | k
      · norm_num [unrootY, rootY, advance, birth, stay, shift, point, yBound]
      · simp [unrootY, rootY, advance, birth, stay, shift, point, yBound]
        intro h
        subst k
        norm_num
  | succ t ih =>
    have h2 : (t : ℝ) + 2 ≠ 0 := by positivity
    have h4 : ((t : ℝ) + 2) + 2 ≠ 0 := by positivity
    have ha : ((t : ℝ) + 2) + 2 = t + 4 := by ring
    have hf : (fun j => unrootY t j - rootY (t + 2) j) =
        (fun j => yBound t * (shift (rootY t) j - rootY t j)) := funext ih
    have hrec : unrootY (t + 1) k - rootY ((t + 1) + 2) k =
        advance (t + 4) (t + 4) (fun j => unrootY t j - rootY (t + 2) j) k := by
      rw [show (t + 1) + 2 = (t + 2) + 1 by omega, unrootY, rootY]
      simp only [Nat.cast_add, Nat.cast_ofNat]
      rw [ha]
      exact (advance_sub _ _ _ _ _).symm
    rw [hrec, hf, advance_scale]
    have hc := advance_gradient ((t : ℝ) + 2) h2 h4 (rootY t) k
    rw [ha] at hc
    rw [hc, ← mul_assoc, yBound_step]
    rfl

/-- The exact distance can be evaluated using the rooted law two leaves smaller. -/
theorem exact_distance (t : ℕ) :
    yDistance t = yBound t / 2 *
      ∑ k ∈ Finset.range (t + 5), |shift (rootY t) k - rootY t k| := by
  unfold yDistance tv
  have he : ∀ k, |rootY (t + 2) k - unrootY t k| =
      yBound t * |shift (rootY t) k - rootY t k| := by
    intro k
    rw [abs_sub_comm, gradient_identity, abs_mul, abs_of_pos (yBound_pos t)]
  simp_rw [he]
  rw [← Finset.mul_sum]
  ring

theorem yule_upper_bound (t : ℕ) : yDistance t ≤ yBound t := by
  have hp := rootY_law t
  have hm : mass (t + 4) (rootY t) = 1 :=
    (mass_extend hp.2.1 (by omega)).trans hp.2.2
  have hms : mass (t + 4) (shift (rootY t)) = 1 := by
    rw [show t + 4 = (t + 3) + 1 by omega, mass_shift]
    exact (mass_extend hp.2.1 (by omega)).trans hp.2.2
  have hs : ∀ k, 0 ≤ shift (rootY t) k := by
    intro k; cases k with
    | zero => exact le_rfl
    | succ k => exact hp.1 k
  have hsum : (∑ k ∈ Finset.range (t + 5),
      |shift (rootY t) k - rootY t k|) ≤ 2 := by
    calc
      _ ≤ ∑ k ∈ Finset.range (t + 5), (shift (rootY t) k + rootY t k) := by
        apply Finset.sum_le_sum
        intro k _
        apply abs_le.mpr
        constructor <;> linarith [hs k, hp.1 k]
      _ = 2 := by
        rw [Finset.sum_add_distrib]
        change mass (t + 4) (shift (rootY t)) + mass (t + 4) (rootY t) = 2
        rw [hms, hm]; norm_num
  rw [exact_distance]
  calc
    _ ≤ yBound t / 2 * 2 := mul_le_mul_of_nonneg_left hsum (div_nonneg (yBound_pos t).le (by norm_num))
    _ = yBound t := by ring

lemma mean_succ (N : ℕ) (p : Mass) :
    mean (N + 1) p = mean N p + ((N : ℝ) + 2) * p (N + 1) := by
  unfold mean
  rw [Finset.sum_range_succ]
  push_cast
  ring

lemma mean_shift (N : ℕ) (p : Mass) :
    mean (N + 1) (shift p) = mean N p + mass N p := by
  change (∑ k ∈ Finset.range ((N + 1) + 1), ((k : ℝ) + 1) * shift p k) = _
  rw [Finset.sum_range_succ']
  simp only [shift, zero_mul, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]
  unfold mean mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma mass_birth (n : ℕ) (d : ℝ) (p : Mass) :
    mass n (birth n d p) = ((n : ℝ) * mass n p - 2 * mean n p) / d := by
  calc
    mass n (birth n d p) = ∑ k ∈ Finset.range (n + 1),
        ((n : ℝ) / d * p k - 2 / d * (((k : ℝ) + 1) * p k)) := by
          apply Finset.sum_congr rfl
          intro k _
          dsimp [birth]
          ring
    _ = (n : ℝ) / d * mass n p - 2 / d * mean n p := by
          simp only [mass, mean, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by ring

theorem advance_mean {n : ℕ} {d : ℝ} {p : Mass} (hp : IsLaw n p) :
    mean (n + 1) (advance n d p) = mean n p + ((n : ℝ) - 2 * mean n p) / d := by
  have hz : stay n d p (n + 1) = 0 := by
    simp [stay, support_zero hp.2.1 (by omega : n < n + 1)]
  calc
    mean (n + 1) (advance n d p) =
        mean (n + 1) (stay n d p) + mean (n + 1) (shift (birth n d p)) := by
          simp [mean, advance, mul_add, Finset.sum_add_distrib]
    _ = mean n (stay n d p) + mean n (birth n d p) + mass n (birth n d p) := by
          rw [mean_succ, hz, mul_zero, add_zero, mean_shift]
          ring
    _ = mean n p + mass n (birth n d p) := by
          congr 1
          unfold mean
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k _
          dsimp [stay, birth]
          ring
    _ = _ := by rw [mass_birth, hp.2.2, mul_one]

/-- The published rooted PDA mean, derived from the concrete recurrence. -/
theorem rootP_mean (t : ℕ) :
    mean (t + 2) (rootP t) =
      ((t : ℝ) + 2) * (t + 1) / (2 * (2 * t + 1)) := by
  induction t with
  | zero => norm_num [rootP, mean, point, Finset.sum_range_succ]
  | succ t ih =>
    rw [rootP, show (t + 1) + 2 = (t + 2) + 1 by omega]
    have hm := advance_mean (rootP_law t) (d := 2 * ((t : ℝ) + 2) - 1)
    simp only [Nat.cast_add, Nat.cast_ofNat] at hm
    rw [hm, ih]
    push_cast
    have h1 : 2 * (t : ℝ) + 1 ≠ 0 := by positivity
    have h3 : 2 * (t : ℝ) + 3 ≠ 0 := by positivity
    have hd : 2 * ((t : ℝ) + 2) - 1 ≠ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) t]
    field_simp
    <;> ring_nf
    <;> field_simp
    <;> ring

/-- The published unrooted PDA mean, derived from the concrete recurrence. -/
theorem unrootP_mean (t : ℕ) :
    mean (t + 4) (unrootP t) =
      ((t : ℝ) + 4) * (t + 3) / (2 * (2 * t + 3)) := by
  induction t with
  | zero => norm_num [unrootP, mean, point, Finset.sum_range_succ]
  | succ t ih =>
    rw [unrootP, show (t + 1) + 4 = (t + 4) + 1 by omega]
    have hm := advance_mean (unrootP_law t) (d := 2 * ((t : ℝ) + 4) - 3)
    simp only [Nat.cast_add, Nat.cast_ofNat] at hm
    rw [hm, ih]
    push_cast
    have h3 : 2 * (t : ℝ) + 3 ≠ 0 := by positivity
    have h5 : 2 * (t : ℝ) + 5 ≠ 0 := by positivity
    have hd : 2 * ((t : ℝ) + 4) - 3 ≠ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) t]
    field_simp
    <;> ring_nf
    <;> field_simp
    <;> ring

theorem pda_mean_gap (t : ℕ) :
    mean (t + 4) (unrootP t) - mean (t + 4) (rootP (t + 2)) =
      ((t : ℝ) + 4) * (t + 3) / ((2 * t + 3) * (2 * t + 5)) := by
  have hr := rootP_mean (t + 2)
  have he : t + 2 + 2 = t + 4 := by omega
  rw [he] at hr
  rw [unrootP_mean, hr]
  push_cast
  have h3 : 2 * (t : ℝ) + 3 ≠ 0 := by positivity
  have h5 : 2 * (t : ℝ) + 5 ≠ 0 := by positivity
  field_simp
  <;> ring

lemma centered_sum (N : ℕ) (p q : Mass) (c : ℝ) :
    (∑ k ∈ Finset.range (N + 1), (((k : ℝ) + 1) - c) * (q k - p k)) =
      mean N q - mean N p - c * (mass N q - mass N p) := by
  calc
    _ = ∑ k ∈ Finset.range (N + 1),
        (((k : ℝ) + 1) * q k - ((k : ℝ) + 1) * p k - c * (q k - p k)) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp only [mean, mass, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]

/-- Mean separation divided by the common support width is a TV lower bound. -/
theorem mean_gap_le_width_tv {n : ℕ} {p q : Mass}
    (hn : 2 ≤ n) (hp : IsLaw n p) (hq : IsLaw n q) :
    mean n q - mean n p ≤ ((n : ℝ) / 2 - 1) * tv n p q := by
  let c : ℝ := ((n : ℝ) + 2) / 4
  let w : ℝ := ((n : ℝ) - 2) / 4
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hw : 0 ≤ w := by dsimp [w]; linarith
  have hterm : ∀ (k : ℕ), (((k : ℝ) + 1) - c) * (q k - p k) ≤ w * |p k - q k| := by
    intro k
    by_cases hk : n < 2 * (k + 1)
    · simp [hp.2.1 k hk, hq.2.1 k hk]
    · have hkr : 2 * ((k : ℝ) + 1) ≤ n := by
        exact_mod_cast (Nat.le_of_not_gt hk)
      have hka : |((k : ℝ) + 1) - c| ≤ w := by
        rw [abs_le]
        dsimp [c, w]
        constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) k]
      calc
        _ ≤ |(((k : ℝ) + 1) - c) * (q k - p k)| := le_abs_self _
        _ = |((k : ℝ) + 1) - c| * |p k - q k| := by rw [abs_mul, abs_sub_comm (q k) (p k)]
        _ ≤ _ := mul_le_mul_of_nonneg_right hka (abs_nonneg _)
  calc
    mean n q - mean n p =
        ∑ k ∈ Finset.range (n + 1), (((k : ℝ) + 1) - c) * (q k - p k) := by
          rw [centered_sum, hp.2.2, hq.2.2]
          ring
    _ ≤ ∑ k ∈ Finset.range (n + 1), w * |p k - q k| :=
          Finset.sum_le_sum (fun k _ => hterm k)
    _ = ((n : ℝ) / 2 - 1) * tv n p q := by
          rw [← Finset.mul_sum]
          unfold tv w
          ring

theorem pda_lower_bound (t : ℕ) : pBound t ≤ pDistance t := by
  have hp : IsLaw (t + 4) (rootP (t + 2)) := by
    simpa [Nat.add_assoc] using rootP_law (t + 2)
  have h := mean_gap_le_width_tv (by omega : 2 ≤ t + 4) hp (unrootP_law t)
  rw [pda_mean_gap] at h
  have hw : 0 < ((t : ℝ) + 2) / 2 := by positivity
  have he : pBound t * (((t : ℝ) + 2) / 2) =
      ((t : ℝ) + 4) * (t + 3) / ((2 * t + 3) * (2 * t + 5)) := by
    unfold pBound
    have h2 : (t : ℝ) + 2 ≠ 0 := by positivity
    have h3 : 2 * (t : ℝ) + 3 ≠ 0 := by positivity
    have h5 : 2 * (t : ℝ) + 5 ≠ 0 := by positivity
    field_simp
    <;> ring
  apply (mul_le_mul_iff_left₀ hw).mp
  rw [he]
  convert h using 1 <;> simp [pDistance, Nat.cast_add, Nat.cast_ofNat] <;> ring

theorem bounds_strictly_separated (t : ℕ) : yBound t < pBound t := by
  have hx : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  unfold yBound pBound
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have h : 0 < 2 * ((t : ℝ) + 2) * (t ^ 3 + 2 * t ^ 2 + t + 6) := by positivity
  nlinarith

/-- Choi--Thompson--Wu's comparison, strictly, for every n = t + 4. -/
theorem cherry_tv_comparison (t : ℕ) :
    yDistance t ≤ yBound t ∧ yBound t < pBound t ∧ pBound t ≤ pDistance t :=
  ⟨yule_upper_bound t, bounds_strictly_separated t, pda_lower_bound t⟩

theorem yule_strictly_below_pda (t : ℕ) : yDistance t < pDistance t := by
  exact lt_of_le_of_lt (yule_upper_bound t)
    (lt_of_lt_of_le (bounds_strictly_separated t) (pda_lower_bound t))

/-- A direct epsilon certificate for convergence, with no asymptotic assumptions. -/
theorem yule_epsilon_bound (t : ℕ) (ε : ℝ) (hε : 0 < ε)
    (ht : 4 / ε < ((t : ℝ) + 3) * (t + 2)) : yDistance t < ε := by
  apply lt_of_le_of_lt (yule_upper_bound t)
  unfold yBound
  apply (div_lt_iff₀ (by positivity)).2
  have h := (div_lt_iff₀ hε).1 ht
  nlinarith

theorem yule_distance_tends_to_zero :
    Filter.Tendsto yDistance Filter.atTop (nhds 0) := by
  have hden : Filter.Tendsto
      (fun t : ℕ => ((t : ℝ) + 3) * (t + 2)) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono
      (f := fun t : ℕ => (t : ℝ)) (fun t => ?_) tendsto_natCast_atTop_atTop
    nlinarith [Nat.cast_nonneg (α := ℝ) t, sq_nonneg (t : ℝ)]
  have hlim : Filter.Tendsto yBound Filter.atTop (nhds 0) :=
    hden.const_div_atTop 4
  apply squeeze_zero _ yule_upper_bound hlim
  intro t
  unfold yDistance tv
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by norm_num)

end CherryTVChallenge
