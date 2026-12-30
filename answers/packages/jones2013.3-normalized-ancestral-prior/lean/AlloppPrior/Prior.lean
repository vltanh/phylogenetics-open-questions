module
public import AlloppPrior.AgeDefs
public import AlloppPrior.Ages
public import AlloppPrior.HistoriesDP

@[expose] public noncomputable section
namespace AlloppPrior
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

theorem normalized_network_prior {r : ℝ} (hr : 0 < r)
    (v : ℕ → ℝ) (hv : ∀ h, 0 < v h) (fuel d t : ℕ)
    (hd : 0 < d + t) (hf : d + 3 * t ≤ fuel + 1) :
    0 < ageDP (dimensionWeight d t v) fuel d t 0 ∧
    ((histories fuel d t).map fun es =>
      (gapMass es.length fun xs =>
        v (hybridCount es) / ageDP (dimensionWeight d t v) fuel d t 0 *
          ageProduct r 0 xs).toReal).sum = 1 := by
  rw [← ageDP_normalizer]
  have h := age_positive (fun es => v (hybridCount es)) fuel d t hd hf (fun _ _ => hv _)
  exact ⟨h, age_normalized hr _ _ (fun _ _ => (hv _).le) h⟩

theorem count_score_mass {r : ℝ} (hr : 0 < r)
    (v : ℕ → ℝ) (hv : ∀ h, 0 ≤ v h) (fuel d t : ℕ) :
    ((histories fuel d t).map fun es =>
      (gapMass es.length fun xs => v (hybridCount es) * ageProduct r 0 xs).toReal).sum =
      ageDP (dimensionWeight d t v) fuel d t 0 := by
  rw [← ageDP_normalizer, ageNormalizer]
  congr 1
  apply List.map_congr_left
  intro es _
  rw [absolute_age_integral hr _ _ (hv _)]
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, ageWeight]
  exact ENNReal.toReal_ofReal (div_nonneg (hv _) (by positivity))

theorem age_prior_positive {r : ℝ} (hr : 0 < r) (w : List Event → ℝ)
    (hs : List (List Event)) (hz : 0 < ageNormalizer w hs)
    (es : List Event) (hw : 0 < w es) (xs : List ℝ) :
    0 < agePrior r w hs es xs := by
  have hp (b : ℝ) : 0 < ageProduct r b xs := by
    induction xs generalizing b with
    | nil => simp [ageProduct]
    | cons x xs ih => exact mul_pos (mul_pos hr (Real.exp_pos _)) (ih (b + x))
  exact mul_pos (div_pos hw hz) (hp 0)

theorem count_score_ratio (r : ℝ) (w : List Event → ℝ)
    (hs : List (List Event)) (hz : ageNormalizer w hs ≠ 0)
    (es fs : List Event) (xs ys : List ℝ) :
    agePrior r w hs es xs / agePrior r w hs fs ys =
    (w es * ageProduct r 0 xs) / (w fs * ageProduct r 0 ys) := by
  simp only [agePrior, div_mul_eq_mul_div]
  exact div_div_div_cancel_right₀ hz _ _

theorem marked_lift_split {I : Type*} [Fintype I] (p : I → ℕ × ℕ) (weight : ℝ) :
    (∑ _b : OrientationIndex p → Bool,
      weight / (2 : ℝ) ^ Fintype.card (OrientationIndex p)) = weight := by
  rw [quotient_density]
  field_simp

end AlloppPrior
