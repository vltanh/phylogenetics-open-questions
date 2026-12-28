import PlanarFan.Geometry

open scoped BigOperators Topology ENNReal
open MeasureTheory Filter

noncomputable section
open scoped Classical

namespace PlanarFan

lemma normalizer_pos : 0 < normalizer := by
  dsimp [normalizer]
  positivity

lemma normalizer_ne_zero : normalizer ≠ 0 := ne_of_gt normalizer_pos

lemma normalizer_sq : normalizer ^ 2 = 2 * Real.pi := by
  dsimp [normalizer]
  exact Real.sq_sqrt (by positivity)

lemma normalPdf_pos (x : ℝ) : 0 < normalPdf x :=
  div_pos (Real.exp_pos _) normalizer_pos

lemma normalPdf_continuous : Continuous normalPdf := by
  unfold normalPdf
  fun_prop

lemma normalTail_zero : normalTail 0 = (1 : ℝ) / 2 := by
  simp [normalTail]

lemma normalTail_hasDerivAt (x : ℝ) : HasDerivAt normalTail (-normalPdf x) x := by
  simpa only [zero_sub] using!
    (hasDerivAt_const x ((1 : ℝ) / 2)).sub
      (normalPdf_continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma normalTail_continuous : Continuous normalTail := by
  exact continuous_iff_continuousAt.mpr (fun x => (normalTail_hasDerivAt x).continuousAt)

lemma edgePrimitive_hasDerivAt (c A B r : ℝ) :
    HasDerivAt (edgePrimitive c A B)
      (normalPdf (r-B) * normalTail (c*r-A)) r := by
  have hc : Continuous (fun s : ℝ => normalPdf (s-B) * normalTail (c*s-A)) :=
    (normalPdf_continuous.comp (continuous_id.sub continuous_const)).mul
      (normalTail_continuous.comp ((continuous_const.mul continuous_id).sub continuous_const))
  simpa [edgePrimitive] using! (hc.integral_hasStrictDerivAt 0 r).hasDerivAt

lemma edgeSquaredCDF_hasDerivAt (c A B t : ℝ) (ht : 0 < t) :
    HasDerivAt (edgeSquaredCDF c A B) (edgeDensity c A B t) t := by
  have h := (edgePrimitive_hasDerivAt c A B (Real.sqrt t)).comp t
    (Real.hasDerivAt_sqrt (ne_of_gt ht))
  simpa [edgeSquaredCDF, edgeDensity, div_eq_mul_inv] using! h

lemma tailProfile_hasDerivAt {n : ℕ} (c w : Fin n → ℝ) (A D x : ℝ) :
    HasDerivAt (tailProfile c w A D) (profileSlope c w D x) x := by
  have hsum : HasDerivAt (fun y => ∑ i, w i * normalTail (c i * y))
      (∑ i, w i * (-normalPdf (c i * x) * c i)) x := by
    exact HasDerivAt.fun_sum (fun i _ =>
      by simpa using! ((normalTail_hasDerivAt (c i*x)).comp x
        ((hasDerivAt_id x).const_mul (c i))).const_mul (w i))
  have h := ((hasDerivAt_const x A).add ((hasDerivAt_id x).const_mul D)).add hsum
  convert h using 1
  · rfl
  · dsimp [profileSlope]
    simp only [zero_add]
    have hs : (∑ i, w i * (-normalPdf (c i*x) * c i)) =
        -(∑ i, w i*c i*normalPdf (c i*x)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hs]
    ring

lemma samplePoint_pos (k : ℕ) : 0 < samplePoint k := by
  dsimp [samplePoint]
  positivity

lemma samplePoint_sq (k : ℕ) : samplePoint k ^ 2 = 2 * ((k : ℝ)+1) := by
  dsimp [samplePoint]
  exact Real.sq_sqrt (by positivity)

/-- Exact standard Gaussian rejection mass in polar coordinates. -/
lemma gaussianRayTail_eq_polar {n : ℕ} (u : Fin n → Point) (mu : Point) (t : ℝ) :
    gaussianRayTail u mu t = polarRayTail u mu t := by
  exact (lintegral_comp_polarCoord_symm (rejectionWeight u mu t)).symm

/-- The polar density expansion used in the radial integral. -/
lemma gaussian_polar_factor (r theta mx my : ℝ) :
    normalPdf (r * Real.cos theta - mx) * normalPdf (r * Real.sin theta - my) =
      Real.exp (-(r^2 + mx^2 + my^2 -
        2*r*(mx*Real.cos theta + my*Real.sin theta))/2) / (2*Real.pi) := by
  have ht := Real.cos_sq_add_sin_sq theta
  have he : -((r*Real.cos theta-mx)^2)/2 - ((r*Real.sin theta-my)^2)/2 =
      -(r^2+mx^2+my^2-2*r*(mx*Real.cos theta+my*Real.sin theta))/2 := by
    have hscaled := congrArg (fun z : ℝ => r^2*z) ht
    nlinarith [hscaled]
  dsimp [normalPdf]
  rw [div_mul_div_comm, ← Real.exp_add]
  rw [neg_div, neg_div, ← sub_eq_add_neg, ← neg_div, he, ← pow_two normalizer, normalizer_sq]

end PlanarFan
