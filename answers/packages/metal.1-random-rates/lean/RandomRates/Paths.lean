import RandomRates.Edges

namespace RandomRates

open scoped BigOperators

variable {n : ℕ}

/-- Evaluate the actual nested sum over independent population environments. -/
theorem pathExpectation_factor (es : List (Edge n)) (z : ℝ) :
    pathExpectation es z = pathAttenuation es * z := by
  induction es with
  | nil => simp [pathExpectation, pathAttenuation]
  | cons e es ih =>
    simp only [pathExpectation, ih, mean_mul_const, pathAttenuation,
      edgeAttenuation, edgePass]
    ring

theorem pair_factorization (left right ancestry : List (Edge n)) (root : ℝ) :
    pairExpectation left right ancestry root =
      pathAttenuation left * pathAttenuation right * ancestralFactor ancestry root := by
  unfold pairExpectation
  rw [pathExpectation_factor, pathExpectation_factor]
  ring

theorem pathAttenuation_pos (es : List (Edge n)) : 0 < pathAttenuation es := by
  induction es with
  | nil => norm_num [pathAttenuation]
  | cons e es ih =>
    exact mul_pos (edgePass_pos e.law e.time) ih

theorem pathAttenuation_le_one (es : List (Edge n)) : pathAttenuation es ≤ 1 := by
  induction es with
  | nil => norm_num [pathAttenuation]
  | cons e es ih =>
    exact (mul_le_mul (edgePass_le_one e.law e.time_nonneg) ih
      (pathAttenuation_pos es).le (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (by ring)

theorem metricPathProduct_pos {es : List (ℝ × ℝ)} (h : PositiveAttenuations es) :
    0 < metricPathProduct es := by
  induction es with
  | nil => norm_num [metricPathProduct]
  | cons e es ih =>
    apply mul_pos (h e (by simp))
    apply ih
    intro x hx
    exact h x (by simp [hx])

/-- The potential correction telescopes along paths, without any clock. -/
theorem metricPath_telescope (parent : ℝ) (es : List (ℝ × ℝ))
    (h : PositiveAttenuations es) :
    metricPathLength parent es = -Real.log (metricPathProduct es) +
      (Real.log (metricPathFinal parent es) - Real.log parent) / 2 := by
  induction es generalizing parent with
  | nil => simp [metricPathLength, metricPathProduct, metricPathFinal]
  | cons e es ih =>
    rcases e with ⟨g, child⟩
    have hg : 0 < g := h (g, child) (by simp)
    have hs : PositiveAttenuations es := by
      intro x hx
      exact h x (by simp [hx])
    rw [metricPathLength, metricPathProduct, metricPathFinal, ih child hs,
      Real.log_mul hg.ne' (metricPathProduct_pos hs).ne']
    unfold edgeLength
    ring

theorem pair_path_metric (F : ℝ) (left right : List (ℝ × ℝ))
    (hF : 0 < F) (hl : PositiveAttenuations left) (hr : PositiveAttenuations right)
    (hlend : metricPathFinal F left = 1) (hrend : metricPathFinal F right = 1) :
    -Real.log (metricPathProduct left * metricPathProduct right * F) =
      metricPathLength F left + metricPathLength F right := by
  rw [metricPath_telescope F left hl, metricPath_telescope F right hr, hlend, hrend]
  rw [Real.log_mul (mul_pos (metricPathProduct_pos hl) (metricPathProduct_pos hr)).ne' hF.ne',
    Real.log_mul (metricPathProduct_pos hl).ne' (metricPathProduct_pos hr).ne']
  simp only [Real.log_one]
  ring

theorem decorate_product (es : List (Edge n)) (F : ℝ) :
    metricPathProduct (decoratePath es F) = pathAttenuation es := by
  induction es generalizing F with
  | nil => rfl
  | cons e es ih =>
    cases es with
    | nil => simp [decoratePath, metricPathProduct, pathAttenuation]
    | cons f fs =>
      simp only [decoratePath, metricPathProduct, pathAttenuation]
      rw [ih, pathAttenuation]

theorem decorate_final (es : List (Edge n)) (F : ℝ) (hne : es ≠ []) :
    metricPathFinal F (decoratePath es F) = 1 := by
  induction es generalizing F with
  | nil => exact (hne rfl).elim
  | cons e es ih =>
    cases es with
    | nil => rfl
    | cons f fs =>
      simp only [decoratePath, metricPathFinal]
      exact ih (edgeUpdate e F) (by simp)

theorem decorate_positive (es : List (Edge n)) (F : ℝ) :
    PositiveAttenuations (decoratePath es F) := by
  induction es generalizing F with
  | nil => simp [decoratePath, PositiveAttenuations]
  | cons e es ih =>
    cases es with
    | nil =>
      intro x hx
      have he : x = (edgeAttenuation e, 1) := by simpa [decoratePath] using hx
      rw [he]
      exact edgePass_pos e.law e.time
    | cons f fs =>
      intro x hx
      simp only [decoratePath, List.mem_cons] at hx
      rcases hx with he | hs
      · rw [he]
        exact edgePass_pos e.law e.time
      · exact ih (edgeUpdate e F) x hs

theorem decorate_length_nonneg (es : List (Edge n)) {F : ℝ}
    (hF0 : 0 < F) (hF1 : F ≤ 1) :
    0 ≤ metricPathLength F (decoratePath es F) := by
  induction es generalizing F with
  | nil => norm_num [decoratePath, metricPathLength]
  | cons e es ih =>
    cases es with
    | nil =>
      simpa [decoratePath, metricPathLength, edgeAttenuation] using
        pendant_edge_nonneg e.law e.time_nonneg hF0 hF1
    | cons f fs =>
      have hchild0 := nextFactor_pos e.law e.coal_pos e.time_nonneg hF0
      have hchild1 := nextFactor_le_one e.law e.coal_pos e.time_nonneg hF0.le hF1
      exact add_nonneg
        (population_edge_nonneg e.law e.coal_pos e.time_nonneg hF0 hF1)
        (ih hchild0 hchild1)

/-- Constructive additivity for every projected pair experiment. No tree metric
or desired factorization is assumed as a hypothesis. -/
theorem constructed_pair_metric (left right ancestry : List (Edge n))
    {root : ℝ} (hroot0 : 0 < root) (hroot1 : root ≤ 1)
    (hl : left ≠ []) (hr : right ≠ []) :
    -Real.log (pairExpectation left right ancestry root) =
      metricPathLength (ancestralFactor ancestry root)
        (decoratePath left (ancestralFactor ancestry root)) +
      metricPathLength (ancestralFactor ancestry root)
        (decoratePath right (ancestralFactor ancestry root)) := by
  have hF := ancestralFactor_bounds ancestry hroot0 hroot1
  have h := pair_path_metric (ancestralFactor ancestry root)
    (decoratePath left (ancestralFactor ancestry root))
    (decoratePath right (ancestralFactor ancestry root)) hF.1
    (decorate_positive _ _) (decorate_positive _ _)
    (decorate_final _ _ hl) (decorate_final _ _ hr)
  rw [decorate_product, decorate_product] at h
  rw [pair_factorization]
  exact h

/-- A finite family of substitution eigenmodes preserves the same split by
summing its independently derived additive lengths. -/
theorem sum_modes_four_point {ι : Type*} [Fintype ι]
    (ab ac ad bc bd cd : ι → ℝ)
    (h1 : ∀ i, ab i + cd i ≤ ac i + bd i)
    (h2 : ∀ i, ac i + bd i = ad i + bc i) :
    (∑ i, ab i) + (∑ i, cd i) ≤ (∑ i, ac i) + (∑ i, bd i) ∧
    (∑ i, ac i) + (∑ i, bd i) = (∑ i, ad i) + (∑ i, bc i) := by
  constructor
  · simpa only [← Finset.sum_add_distrib] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => h1 i)
  · simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => h2 i)

end RandomRates
