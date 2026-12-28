module

public import StarStickiness.Model
public import StarStickiness.Persistence

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Classical

variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

theorem positive_pieces (z y : E → ℝ) : affinePieces (fun d => positivePart z d y) := by
  intro d u v t hu hv he
  simp only [positivePart,direction_on hu,direction_on hv,direction_contrast,contrast]
  rcases le_total (d (highMin (y-z) d)) (d (lowMax (y-z) d)) with h|h
  · rw [max_eq_left (sub_nonpos.mpr (hv.order h)),max_eq_left (sub_nonpos.mpr h),
      max_eq_left (sub_nonpos.mpr (hu.order h))]
    ring
  rw [max_eq_right (sub_nonneg.mpr (hv.order h)),max_eq_right (sub_nonneg.mpr h),
    max_eq_right (sub_nonneg.mpr (hu.order h)),he,he]
  ring

theorem radial_pieces (z y : E → ℝ) (r b : ℝ) : affinePieces (fun d => radial z d r b y) := by
  intro d u v t hu hv he
  simp only [radial,score_pieces z y d u v t hu hv he,positive_pieces z y d u v t hu hv he]
  ring

theorem positive_moments (law : Measure (E → ℝ)) [IsFiniteMeasure law] (z d : E → ℝ) :
    Measurable (positivePart z d) ∧ MemLp (positivePart z d) 2 law := by
  have hm : Measurable (positivePart z d) :=
    measurable_const.max ((direction_measurable d).comp (measurable_center z))
  refine ⟨hm,MemLp.of_bound hm.aestronglyMeasurable (Radius d) ?_⟩
  filter_upwards with y
  rw [Real.norm_eq_abs,positivePart,abs_of_nonneg (le_max_left _ _)]
  exact max_le (radius_nn _) ((le_abs_self _).trans (direction_bound _ _))

theorem radial_moments (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (z d : E → ℝ) (r b : ℝ) :
    Measurable (radial z d r b) ∧ MemLp (radial z d r b) 2 law := by
  obtain ⟨hm,hi⟩ := positive_moments law z d
  have hg : MemLp (score z d) 2 law :=
    (memLp_two_iff_integrable_sq (fan_score_measurable z d).aestronglyMeasurable).mpr
      (fan_score_integrable law h2 z d).2
  exact ⟨(measurable_const.mul (fan_score_measurable z d)).add
    (measurable_const.mul ((measurable_const.mul hm).sub measurable_const)),
    (hg.const_mul 2).add (((hi.const_mul (2*b)).sub (memLp_const (b^2))).const_mul r)⟩

theorem radial_mean (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (z d : E → ℝ) (r b : ℝ) :
    (∫ y, radial z d r b y ∂law) =
      2 * (∫ y, score z d y ∂law) + r * (2*b * (∫ y, positivePart z d y ∂law) - b^2) := by
  have hi := (positive_moments law z d).2.integrable (by norm_num)
  have hg := (fan_score_integrable law h2 z d).1
  unfold radial
  rw [integral_add (hg.const_mul 2) (show Integrable (fun y => r * (2*b * positivePart z d y - b^2)) law from
    ((hi.const_mul (2*b)).sub (integrable_const (b^2))).const_mul r), integral_const_mul, integral_const_mul,
    integral_sub (hi.const_mul (2*b)) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul]

theorem radial_bound (z v y : E → ℝ) {r : ℝ} (hr : 0 ≤ r) (b : ℝ)
    (hv : 0 < Radius (v-z)) (hs : r ≤ Radius (v-z)) :
    Radius (v-z) * radial z (normalizeDir (v-z)) r b y ≤ lossDelta z v y := by
  let d := normalizeDir (v-z)
  let s := Radius (v-z)
  let p := positivePart z d y
  have hd : s * p ≤ |Radius (v-y) - Radius (z-y)| := by
    have h : Radius (y-z) + direction (y-z) (v-z) ≤ Radius (v-y) := by
      rw [direction_contrast]
      have he : (fun e => (v-z) e - (y-z) e) = v-y := by ext; simp
      rw [← he]
      exact distance_support _ _
    have hh : direction (y-z) (v-z) = s * direction (y-z) d := by
      simp only [s,d,direction_on (normalize_coarser hv),direction_contrast,contrast,normalizeDir]
      field_simp
      ring
    change s * max _ _ ≤ _
    rw [mul_max_of_nonneg _ _ hv.le,mul_zero,← hh]
    rw [radius_symm y z] at h
    exact max_le (abs_nonneg _) ((by linarith : direction (y-z) (v-z) ≤
      Radius (v-y) - Radius (z-y)).trans (le_abs_self _))
  have hl : s * r * (2 * b * p - b^2) ≤ (Radius (v-y) - Radius (z-y)) ^ 2 := by
    apply le_trans (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (p-b)] :
      2*b*p-b^2 ≤ p^2) (mul_nonneg hv.le hr))
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hv.le) (sq_nonneg p))
    rw [← pow_two,← mul_pow]
    exact (pow_le_pow_left₀ (mul_nonneg hv.le (le_max_left _ _)) hd 2).trans_eq (sq_abs _)
  refine le_trans ?_ (pointwise_gap v z y)
  rw [score_norm hv,radial]
  unfold s p d at hl
  linarith

theorem radial_lower (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) {C : Finset (Facet E)} {z : E → ℝ}
    (hz : fits C z) (h : ∀ u, fits C u → PopulationLoss law z ≤ PopulationLoss law u)
    {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ d, elementary d → tangent C z d → b ≤ ∫ y, positivePart z d y ∂law)
    {r : ℝ} (hr : 0 ≤ r) (d : E → ℝ) (he : elementary d) (ht : tangent C z d) :
    r * b^2 ≤ ∫ y, radial z d r b y ∂law := by
  have h1 := (Proofs.cone_law_criterion law h2 hz).mp h d he ht
  have h2' := mul_le_mul_of_nonneg_left (hp d he ht) (mul_nonneg hr hb)
  rw [radial_mean law h2]
  linarith

theorem Proofs.variance_bound (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) {C : Finset (Facet E)} {z : E → ℝ}
    (hz : fits C z) (h : ∀ u, fits C u → PopulationLoss law z ≤ PopulationLoss law u)
    {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ d, elementary d → tangent C z d → b ≤ ∫ y, positivePart z d y ∂law)
    {v : E → ℝ} (hv : fits C v) :
    b^2 * Radius (v-z)^2 ≤ PopulationLoss law v - PopulationLoss law z := by
  rcases (radius_nn (v-z)).eq_or_lt with he|hs
  · rw [population_agree law he.symm,← he]
    simp
  let s := Radius (v-z)
  let A (d : E → ℝ) := ∫ y, radial z d s b y ∂law
  have hi (d : E → ℝ) := (radial_moments law h2 z d s b).2.integrable (by norm_num)
  have hA : affinePieces A := by
    intro d u w t hu hw hd
    have ht : Integrable (fun y => radial z u s b y - radial z d s b y) law := (hi u).sub (hi d)
    unfold A
    rw [← integral_sub (hi u) (hi d),← integral_const_mul,← integral_add (hi d) (ht.const_mul t)]
    exact integral_congr_ae (Eventually.of_forall fun y => radial_pieces z y s b d u w t hu hw hd)
  obtain ⟨d,hd,hc,hl⟩ := hA.elementary_le (normalize_unit hs)
  have ht := hc.tangent ((normalize_coarser hs).tangent (tangent_segment hz hv))
  have hl' := (radial_lower law h2 hz h hb hp hs.le d hd ht).trans hl
  have hh := integral_mono ((hi (normalizeDir (v-z))).const_mul s) (delta_integrable law h2 z v).1
    (fun y => radial_bound z v y hs.le b hs le_rfl)
  rw [integral_const_mul,delta_mean law h2] at hh
  have h' := (mul_le_mul_of_nonneg_left hl' hs.le).trans hh
  linarith


end StarStickinessDraft
