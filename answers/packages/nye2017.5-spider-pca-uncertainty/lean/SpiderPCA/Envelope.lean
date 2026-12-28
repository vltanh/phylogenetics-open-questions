import SpiderPCA.Defs

noncomputable section
namespace SpiderPCA
variable {α : Type*} [eqAlpha : DecidableEq α]

lemma envelope_nonneg (xs : List (Point α)) (j : α) : 0 ≤ envelope xs j := by
  induction xs with
  | nil => simp [envelope]
  | cons x xs ih => exact le_trans ih (le_max_right _ _)

lemma radius_le_envelope (xs : List (Point α)) (j : α) (x : Point α)
    (hx : x ∈ xs) (hj : x.ray = j) : x.radius ≤ envelope xs j := by
  induction xs with
  | nil => simp at hx
  | cons y xs ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst y
      simpa [envelope, hj] using
        (le_max_left x.radius (envelope xs j))
    · exact (ih h).trans (le_max_right _ _)

lemma envelope_capped (D : List (Datum α)) (j : α) :
    Capped D j (envelope (D.map Datum.point) j) := by
  intro x hx hj _
  exact radius_le_envelope _ j x.point (List.mem_map.mpr ⟨x, hx, rfl⟩) hj

lemma envelope_le_bound (xs : List (Point α)) (j : α) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ x ∈ xs, x.ray = j → x.radius ≤ a) : envelope xs j ≤ a := by
  induction xs with
  | nil => simpa [envelope] using ha
  | cons x xs ih =>
    change max (if x.ray = j then x.radius else 0) (envelope xs j) ≤ a
    apply max_le
    · split_ifs with hj
      · exact h x (by simp) hj
      · exact ha
    · exact ih (fun y hy hj => h y (by simp [hy]) hj)

/-- The smallest admissible endpoint is exactly the positive-weight support maximum. -/
theorem canonical_cap_iff (D : List (Datum α)) (j : α) (a : ℝ) (ha : 0 ≤ a) :
    Capped D j a ↔ supportEnvelope D j ≤ a := by
  constructor
  · intro h
    apply envelope_le_bound _ j a ha
    intro y hy hj
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    have hx' := List.mem_filter.mp hx
    exact h x hx'.1 hj (of_decide_eq_true hx'.2)
  · intro h x hx hj hw
    have hm : x.point ∈ supportPoints D := by
      apply List.mem_map.mpr
      refine ⟨x, ?_, rfl⟩
      simp [hx, hw]
    exact (radius_le_envelope _ j x.point hm hj).trans h

/-- Resampling cannot enlarge any coordinate endpoint. -/
theorem resampling_envelope (xs ys : List (Point α))
    (h : ∀ y ∈ ys, y ∈ xs) (j : α) : envelope ys j ≤ envelope xs j := by
  induction ys with
  | nil => simpa [envelope] using envelope_nonneg xs j
  | cons y ys ih =>
    have hy : y ∈ xs := h y (by simp)
    have ht : ∀ z ∈ ys, z ∈ xs := fun z hz => h z (by simp [hz])
    change max (if y.ray = j then y.radius else 0) (envelope ys j) ≤ envelope xs j
    apply max_le
    · split_ifs with hj
      · exact radius_le_envelope xs j y hy hj
      · exact envelope_nonneg xs j
    · exact ih ht

lemma envelope_lt_iff (xs : List (Point α)) (j : α) (R : ℝ) (hR : 0 < R) :
    envelope xs j < R ↔ ∀ x ∈ xs, x.ray = j → x.radius < R := by
  induction xs with
  | nil => simp [envelope, hR]
  | cons x xs ih =>
    change max (if x.ray = j then x.radius else 0) (envelope xs j) < R ↔ _
    rw [max_lt_iff, ih]
    by_cases hj : x.ray = j <;> simp [hj, hR]

/-- Deterministic obstruction behind every endpoint percentile band. -/
theorem endpoint_band_misses (xs : List (Point α)) (j : α) (R : ℝ) (hR : 0 < R)
    (hxs : ∀ x ∈ xs, x.ray = j → x.radius < R) (C : Set ℝ)
    (hC : C ⊆ Set.Iic (envelope xs j)) : R ∉ C := by
  intro h
  exact (not_le_of_gt ((envelope_lt_iff xs j R hR).mpr hxs)) (hC h)

open MeasureTheory
/-- Exact zero coverage; sample size, dependence, and resample count are unrestricted. -/
theorem zero_endpoint_coverage {Ω : Type*} [instMeasurableSpaceΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (xs : Ω → List (Point α)) (j : α) (R : ℝ) (hR : 0 < R)
    (hxs : ∀ᵐ ω ∂μ, ∀ x ∈ xs ω, x.ray = j → x.radius < R)
    (C : Ω → Set ℝ) (hC : ∀ ω, C ω ⊆ Set.Iic (envelope (xs ω) j)) :
    μ {ω | R ∈ C ω} = 0 := by
  have hn : ∀ᵐ ω ∂μ, ¬ R ∈ C ω := by
    filter_upwards [hxs] with ω hω
    exact endpoint_band_misses (xs ω) j R hR hω (C ω) (hC ω)
  simpa only [not_not] using (ae_iff.mp hn)

/-- Calibrated upper endpoint: an exact maximum CDF gives an exact error probability.
The CDF hypothesis, rather than an unproved iid-model bridge, is explicit. -/
theorem calibrated_maximum_bound {Ω : Type*} [instMeasurableSpaceΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (M : Ω → ℝ) (R q : ℝ) (m : ℕ) (hR : 0 < R) (hq : 0 < q) (hq1 : q ≤ 1)
    (hCDF : ∀ t, 0 < t → t ≤ R → μ {ω | M ω < t} = (ENNReal.ofReal (t / R))^m) :
    μ {ω | M ω / q < R} = (ENNReal.ofReal q)^m := by
  have ht : 0 < R*q := mul_pos hR hq
  have htR : R*q ≤ R := by nlinarith
  have he : {ω | M ω / q < R} = {ω | M ω < R*q} := by
    ext ω
    exact div_lt_iff₀ hq
  rw [he, hCDF (R*q) ht htR]
  have hdiv : R*q / R = q := by field_simp [ne_of_gt hR]
  rw [hdiv]

end SpiderPCA
