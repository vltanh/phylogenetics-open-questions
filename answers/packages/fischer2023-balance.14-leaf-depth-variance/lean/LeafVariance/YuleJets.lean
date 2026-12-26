import LeafVariance.YuleCertificates

namespace LeafVariance

def jet0 (r k : ℕ) : ℚ :=
  ∏ j ∈ Finset.range k, ((j : ℚ) + 1 + r) / ((j : ℚ) + 1)

def jetH (r k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range k, 1 / ((j : ℚ) + 1 + r)

def jetH2 (r k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range k, 1 / (((j : ℚ) + 1 + r) ^ 2)

def jet1 (r k : ℕ) : ℚ := jet0 r k * jetH r k

def jet2 (r k : ℕ) : ℚ := jet0 r k * (jetH r k ^ 2 - jetH2 r k) / 2

@[simp] theorem jet0_zero (r : ℕ) : jet0 r 0 = 1 := by simp [jet0]
@[simp] theorem jet1_zero (r : ℕ) : jet1 r 0 = 0 := by simp [jet1, jetH]
@[simp] theorem jet2_zero (r : ℕ) : jet2 r 0 = 0 := by simp [jet2, jetH, jetH2]

theorem jet0_step (r k : ℕ) :
    ((k : ℚ) + 1) * jet0 r (k + 1) =
      ((k : ℚ) + 1 + r) * jet0 r k := by
  have hk : (k : ℚ) + 1 ≠ 0 := by positivity
  simp only [jet0, Finset.prod_range_succ]
  field_simp [hk] <;> ring

theorem jet1_step (r k : ℕ) :
    ((k : ℚ) + 1) * jet1 r (k + 1) =
      ((k : ℚ) + 1 + r) * jet1 r k + jet0 r k := by
  have hk : (k : ℚ) + 1 ≠ 0 := by positivity
  have hkr : (k : ℚ) + 1 + r ≠ 0 := by positivity
  simp only [jet1, jet0, jetH, Finset.prod_range_succ, Finset.sum_range_succ]
  field_simp [hk, hkr] <;> ring

theorem jet2_step (r k : ℕ) :
    ((k : ℚ) + 1) * jet2 r (k + 1) =
      ((k : ℚ) + 1 + r) * jet2 r k + jet1 r k := by
  have hk : (k : ℚ) + 1 ≠ 0 := by positivity
  have hkr : (k : ℚ) + 1 + r ≠ 0 := by positivity
  simp only [jet2, jet1, jet0, jetH, jetH2,
    Finset.prod_range_succ, Finset.sum_range_succ]
  field_simp [hk, hkr] <;> ring

theorem sum_flatMap {α β : Type*} (xs : List α) (g : α → List β) (f : β → ℚ) :
    ((xs.flatMap g).map f).sum =
      (xs.map (fun x => ((g x).map f).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

def yuleMoment (k : ℕ) (f : Stats → ℚ) : ℚ :=
  yuleExpectation k (fun xs => f (statistics xs))

@[simp] theorem yuleMoment_zero (f : Stats → ℚ) :
    yuleMoment 0 f = f (statistics [0]) := by
  simp [yuleMoment, yuleExpectation, depthHistories]

@[simp] theorem yuleMoment_zero_function (k : ℕ) :
    yuleMoment k (fun _ => 0) = 0 := by
  simp [yuleMoment, yuleExpectation]

theorem yuleMoment_add (k : ℕ) (f g : Stats → ℚ) :
    yuleMoment k (fun x => f x + g x) = yuleMoment k f + yuleMoment k g := by
  simp only [yuleMoment, yuleExpectation, sum_map_add]
  ring

theorem yuleMoment_smul (k : ℕ) (a : ℚ) (f : Stats → ℚ) :
    yuleMoment k (fun x => a * f x) = a * yuleMoment k f := by
  simp only [yuleMoment, yuleExpectation, sum_map_smul]
  ring

/-- The recurrence is derived from the literal expansion experiment. -/
theorem yuleMoment_growth (k : ℕ) (f g : Stats → ℚ) (r : ℕ)
    (h : ∀ xs : List ℚ,
      ((splitDepths xs).map (fun ys => f (statistics ys))).sum =
        ((xs.length : ℚ) + r) * f (statistics xs) + g (statistics xs)) :
    ((k : ℚ) + 1) * yuleMoment (k + 1) f =
      ((k : ℚ) + 1 + r) * yuleMoment k f + yuleMoment k g := by
  have hk : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have hsum :
      (depthHistories k).map (fun xs =>
        ((splitDepths xs).map (fun ys => f (statistics ys))).sum) =
      (depthHistories k).map (fun xs =>
        ((k : ℚ) + 1 + r) * f (statistics xs) + g (statistics xs)) := by
    apply List.map_congr_left
    intro xs hxs
    rw [h, history_leaf_count k xs hxs]
    push_cast <;> rfl
  simp only [yuleMoment, yuleExpectation, depthHistories, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [sum_flatMap, hsum, sum_map_add, sum_map_smul]
  field_simp [hk, hk1] <;> ring

/-- Three-step eigenchains, solved by finite products and finite harmonic sums. -/
theorem eigenchain_moments (r : ℕ) (f g h : Stats → ℚ)
    (hf : ∀ xs, ((splitDepths xs).map (fun ys => f (statistics ys))).sum =
      ((xs.length : ℚ) + r) * f (statistics xs) + g (statistics xs))
    (hg : ∀ xs, ((splitDepths xs).map (fun ys => g (statistics ys))).sum =
      ((xs.length : ℚ) + r) * g (statistics xs) + h (statistics xs))
    (hh : ∀ xs, ((splitDepths xs).map (fun ys => h (statistics ys))).sum =
      ((xs.length : ℚ) + r) * h (statistics xs) + 0)
    (k : ℕ) :
    yuleMoment k f = f (statistics [0]) * jet0 r k +
        g (statistics [0]) * jet1 r k + h (statistics [0]) * jet2 r k ∧
    yuleMoment k g = g (statistics [0]) * jet0 r k +
        h (statistics [0]) * jet1 r k ∧
    yuleMoment k h = h (statistics [0]) * jet0 r k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hk : (k : ℚ) + 1 ≠ 0 := by positivity
      constructor
      · apply mul_left_cancel₀ hk
        rw [yuleMoment_growth k f g r hf, ih.1, ih.2.1]
        calc
          _ = f (statistics [0]) * (((k : ℚ) + 1) * jet0 r (k + 1)) +
                g (statistics [0]) * (((k : ℚ) + 1) * jet1 r (k + 1)) +
                h (statistics [0]) * (((k : ℚ) + 1) * jet2 r (k + 1)) := by
                  rw [jet0_step, jet1_step, jet2_step]
                  ring
          _ = _ := by ring
      constructor
      · apply mul_left_cancel₀ hk
        rw [yuleMoment_growth k g h r hg, ih.2.1, ih.2.2]
        calc
          _ = g (statistics [0]) * (((k : ℚ) + 1) * jet0 r (k + 1)) +
                h (statistics [0]) * (((k : ℚ) + 1) * jet1 r (k + 1)) := by
                  rw [jet0_step, jet1_step]
                  ring
          _ = _ := by ring
      · apply mul_left_cancel₀ hk
        rw [yuleMoment_growth k h (fun _ => 0) r hh,
          yuleMoment_zero_function, ih.2.2]
        rw [add_zero]
        calc
          _ = h (statistics [0]) * (((k : ℚ) + 1) * jet0 r (k + 1)) := by
                  rw [jet0_step]
                  ring
          _ = _ := by ring

theorem eigen_moment (r : ℕ) (f : Stats → ℚ)
    (hf : ∀ xs, ((splitDepths xs).map (fun ys => f (statistics ys))).sum =
      ((xs.length : ℚ) + r) * f (statistics xs) + 0)
    (k : ℕ) : yuleMoment k f = f (statistics [0]) * jet0 r k := by
  have hzero : ∀ xs : List ℚ,
      ((splitDepths xs).map (fun _ => (0 : ℚ))).sum =
        ((xs.length : ℚ) + r) * 0 + 0 := by intro xs; simp
  simpa using (eigenchain_moments r f (fun _ => 0) (fun _ => 0)
    hf hzero hzero k).1

/-- Yule normalization, without importing a distributional recurrence. -/
theorem yule_normalized (k : ℕ) : yuleExpectation k (fun _ => 1) = 1 := by
  have hk : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  simp only [yuleExpectation, sum_map_constant, depthHistories_length, mul_one]
  exact div_self hk

/-- Exact second unnormalised central moment, with no unevaluated tree moment. -/
def yuleW2Jets (k : ℕ) : ℚ :=
  (-140 / 3) * jet0 1 k +
  (-104) * jet0 2 k + (-124) * jet1 2 k + 96 * jet2 2 k +
  (-60) * jet0 3 k + (-204) * jet1 3 k + (-288) * jet2 3 k +
  (632 / 3) * jet0 4 k + (-80) * jet1 4 k + 192 * jet2 4 k

theorem yule_W2 (k : ℕ) :
    yuleMoment k (fun x => varianceNumerator x ^ 2) = yuleW2Jets k := by
  have h1 := eigen_moment 1 cert11 expansion11 k
  have h2 := (eigenchain_moments 2 cert21 cert22 cert23
    expansion21 expansion22 expansion23 k).1
  have h3 := (eigenchain_moments 3 cert31 cert32 cert33
    expansion31 expansion32 expansion33 k).1
  have h4 := (eigenchain_moments 4 cert41 cert42 cert43
    expansion41 expansion42 expansion43 k).1
  simp only [initial11] at h1
  simp only [initial21, initial22, initial23] at h2
  simp only [initial31, initial32, initial33] at h3
  simp only [initial41, initial42, initial43] at h4
  simp_rw [second_decomposition]
  rw [yuleMoment_add, yuleMoment_add, yuleMoment_add, h1, h2, h3, h4]
  simp only [yuleW2Jets]
  ring

theorem yule_W (k : ℕ) :
    yuleMoment k varianceNumerator = 4 * jet0 1 k - 4 * jet0 2 k + 4 * jet1 2 k := by
  have h1 := eigen_moment 1 cert51 expansion51 k
  have hzero : ∀ xs : List ℚ,
      ((splitDepths xs).map (fun _ => (0 : ℚ))).sum =
        ((xs.length : ℚ) + 2) * 0 + 0 := by intro xs; simp
  have h2 := (eigenchain_moments 2 cert52 cert53 (fun _ => 0)
    expansion52 expansion53 hzero k).1
  simp only [initial51] at h1
  simp only [initial52, initial53, zero_mul, add_zero] at h2
  rw [show varianceNumerator = (fun x => cert51 x + cert52 x) from
    funext first_decomposition]
  rw [yuleMoment_add, h1, h2]
  ring

end LeafVariance
