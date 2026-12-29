import YuleAnomaly.Defs

namespace YuleAnomaly

theorem sum_map_scale (c : ℕ) (xs : List ℕ) :
    (xs.map fun x => c * x).sum = c * xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem squareMass_append (xs ys : List ℕ) :
    squareMass (xs ++ ys) = squareMass xs + squareMass ys := by
  induction xs with
  | nil => simp [squareMass]
  | cons x xs ih => simp [squareMass, ih, Nat.add_assoc]

theorem maxCount_append (xs ys : List ℕ) :
    maxCount (xs ++ ys) = max (maxCount xs) (maxCount ys) := by
  induction xs with
  | nil => simp [maxCount]
  | cons x xs ih => simp [maxCount, ih, max_assoc]

theorem squareMass_map_scale (c : ℕ) (xs : List ℕ) :
    squareMass (xs.map fun x => c * x) = c ^ 2 * squareMass xs := by
  induction xs with
  | nil => simp [squareMass]
  | cons x xs ih => simp only [List.map_cons, squareMass, ih]; ring

theorem maxCount_map_scale (c : ℕ) (xs : List ℕ) :
    maxCount (xs.map fun x => c * x) = c * maxCount xs := by
  induction xs with
  | nil => simp [maxCount]
  | cons x xs ih =>
    simp only [List.map_cons, maxCount, ih]
    rw [mul_max]

theorem productCounts_sum (c : ℕ) (xs ys : List ℕ) :
    (productCounts c xs ys).sum = c * xs.sum * ys.sum := by
  induction xs with
  | nil => simp [productCounts]
  | cons x xs ih =>
    simp only [productCounts, List.flatMap_cons, List.sum_append] at *
    rw [sum_map_scale, ih]
    simp only [List.sum_cons]
    ring

theorem productCounts_square (c : ℕ) (xs ys : List ℕ) :
    squareMass (productCounts c xs ys) = c ^ 2 * squareMass xs * squareMass ys := by
  induction xs with
  | nil => simp [productCounts, squareMass]
  | cons x xs ih =>
    simp only [productCounts, List.flatMap_cons] at *
    rw [squareMass_append, squareMass_map_scale, ih]
    simp only [squareMass]
    ring

theorem productCounts_max (c : ℕ) (xs ys : List ℕ) :
    maxCount (productCounts c xs ys) = c * maxCount xs * maxCount ys := by
  induction xs with
  | nil => simp [productCounts, maxCount]
  | cons x xs ih =>
    simp only [productCounts, List.flatMap_cons] at *
    rw [maxCount_append, maxCount_map_scale, ih]
    change max (c * x * maxCount ys) (c * maxCount xs * maxCount ys) =
      c * max x (maxCount xs) * maxCount ys
    rw [mul_max, max_mul]

theorem sum_flatten {α : Type*} (xs : List α) (f : α → List ℕ) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, List.sum_append]

theorem square_flatten {α : Type*} (xs : List α) (f : α → List ℕ) :
    squareMass (xs.flatMap f) = (xs.map fun x => squareMass (f x)).sum := by
  induction xs with
  | nil => simp [squareMass]
  | cons x xs ih => simp [squareMass_append, ih]

theorem max_flatten {α : Type*} (xs : List α) (f : α → List ℕ) :
    maxCount (xs.flatMap f) = maxCount (xs.map fun x => maxCount (f x)) := by
  induction xs with
  | nil => simp [maxCount]
  | cons x xs ih => simp [maxCount_append, maxCount, ih]

theorem sum_map_constant {α : Type*} (xs : List α) (f : α → ℕ) (c : ℕ)
    (h : ∀ x ∈ xs, f x = c) : (xs.map f).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, f y = c := fun y hy => h y (by simp [hy])
    simp only [List.map_cons, List.sum_cons, List.length_cons, hx, ih ht]
    ring

/-- The total ranking weight is exactly the Yule history denominator. -/
theorem counts_normalization (m : ℕ) : (counts m).sum = m.factorial := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [counts]
    | succ m =>
      rw [counts, sum_flatten]
      have hk : ∀ k : Fin (m + 1),
          (productCounts (Nat.choose m k.val) (counts k.val)
            (counts (m - k.val))).sum = m.factorial := by
        intro k
        rw [productCounts_sum, ih k.val (by omega), ih (m - k.val) (by omega)]
        exact Nat.choose_mul_factorial_mul_factorial (by omega)
      rw [sum_map_constant _ _ m.factorial (fun k _ => hk k)]
      simp [Nat.factorial_succ]

/-- O(m)-term recurrence; m counts internal vertices, so taxa = m+1. -/
theorem secondMass_recurrence (m : ℕ) :
    secondMass (m + 1) = ((List.finRange (m + 1)).map fun k =>
      (Nat.choose m k.val) ^ 2 * secondMass k.val * secondMass (m - k.val)).sum := by
  simp only [secondMass, counts, square_flatten, productCounts_square]

theorem maxRankings_recurrence (m : ℕ) :
    maxRankings (m + 1) = maxCount ((List.finRange (m + 1)).map fun k =>
      Nat.choose m k.val * maxRankings k.val * maxRankings (m - k.val)) := by
  simp only [maxRankings, counts, max_flatten, productCounts_max]

/-- The integer threshold gains one unit over the ordinary Markov bound. -/
theorem moment_pointwise (K h : ℕ) :
    (K + 1) * h ≤ K * (if h ≤ K then h else 0) + h ^ 2 := by
  by_cases hh : h ≤ K
  · simp only [if_pos hh]
    have hsq : h ≤ h ^ 2 := by
      by_cases hz : h = 0
      · simp [hz]
      · have : 1 ≤ h := by omega
        nlinarith
    nlinarith
  · simp only [if_neg hh, Nat.mul_zero, Nat.zero_add]
    have : K + 1 ≤ h := by omega
    nlinarith

theorem moment_mass (K : ℕ) (xs : List ℕ) :
    (K + 1) * xs.sum ≤ K * goodMass K xs + squareMass xs := by
  induction xs with
  | nil => simp [goodMass, squareMass]
  | cons x xs ih =>
    simp only [List.sum_cons, goodMass, squareMass]
    have hx := moment_pointwise K x
    nlinarith

theorem normalized_moment_bound (K : ℕ) (xs : List ℕ)
    (hK : 0 < K) (hS : 0 < xs.sum) :
    max 0 (1 - (((squareMass xs : ℝ) / xs.sum) - 1) / K) ≤
      (goodMass K xs : ℝ) / xs.sum := by
  have kpos : (0 : ℝ) < K := by exact_mod_cast hK
  have spos : (0 : ℝ) < xs.sum := by exact_mod_cast hS
  have hm : ((K : ℝ) + 1) * (xs.sum : ℝ) ≤
      (K : ℝ) * (goodMass K xs : ℝ) + (squareMass xs : ℝ) := by
    exact_mod_cast moment_mass K xs
  apply max_le
  · positivity
  · apply (le_div_iff₀ spos).mpr
    have ke : (K : ℝ) ≠ 0 := ne_of_gt kpos
    have se : (xs.sum : ℝ) ≠ 0 := ne_of_gt spos
    apply le_of_mul_le_mul_left ?_ kpos
    have he : (K : ℝ) *
        ((1 - (((squareMass xs : ℝ) / xs.sum) - 1) / K) * xs.sum) =
        ((K : ℝ) + 1) * xs.sum - squareMass xs := by
      field_simp [ke, se]
      ring
    rw [he]
    linarith

theorem weighted_threshold (K : ℕ) (xs : List ℕ) (v : ℝ) (f : ℕ → ℝ)
    (hf : ∀ h ∈ xs, 0 ≤ f h) (hv : ∀ h ∈ xs, h ≤ K → v ≤ f h) :
    v * (goodMass K xs : ℝ) ≤ (xs.map fun (h : ℕ) => (h : ℝ) * f h).sum := by
  induction xs with
  | nil => simp [goodMass]
  | cons x xs ih =>
    have ht := ih (fun y hy => hf y (by simp [hy]))
      (fun y hy hK => hv y (by simp [hy]) hK)
    have hx : v * ((if x ≤ K then x else 0 : ℕ) : ℝ) ≤ (x : ℝ) * f x := by
      by_cases hK : x ≤ K
      · simp only [if_pos hK]
        have h := mul_le_mul_of_nonneg_left (hv x (by simp) hK) (Nat.cast_nonneg x : (0 : ℝ) ≤ x)
        simpa [mul_comm] using h
      · simp only [if_neg hK, Nat.cast_zero, mul_zero]
        exact mul_nonneg (Nat.cast_nonneg x) (hf x (by simp))
    simp only [goodMass, Nat.cast_add, List.map_cons, List.sum_cons]
    nlinarith

/-- Finite certificate aggregation, with the underlying stochastic CDF supplied separately. -/
theorem moment_certificate (K : ℕ) (xs : List ℕ) (v : ℝ) (f : ℕ → ℝ)
    (hK : 0 < K) (hS : 0 < xs.sum) (hv0 : 0 ≤ v)
    (hf : ∀ h ∈ xs, 0 ≤ f h) (hv : ∀ h ∈ xs, h ≤ K → v ≤ f h) :
    max 0 (1 - (((squareMass xs : ℝ) / xs.sum) - 1) / K) * v ≤
      (xs.map fun (h : ℕ) => (h : ℝ) * f h).sum / xs.sum := by
  have spos : (0 : ℝ) < xs.sum := by exact_mod_cast hS
  calc
    _ ≤ ((goodMass K xs : ℝ) / xs.sum) * v :=
      mul_le_mul_of_nonneg_right (normalized_moment_bound K xs hK hS) hv0
    _ = (v * (goodMass K xs : ℝ)) / xs.sum := by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (weighted_threshold K xs v f hf hv)
        (le_of_lt (inv_pos.mpr spos))
      simpa [div_eq_mul_inv] using h

end YuleAnomaly
