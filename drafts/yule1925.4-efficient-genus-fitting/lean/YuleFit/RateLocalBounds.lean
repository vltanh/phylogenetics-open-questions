module
public import YuleFit.RateBounds
@[expose] public noncomputable section
namespace YuleFit
open scoped Topology
open Filter

/-- Actual score and its first two derivatives have polynomial envelopes on one parameter neighborhood. -/
lemma rate_tensors_locally_bounded (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℝ × ℝ in nhds (t,ρ), 0 < q.1 ∧ 0 < q.2 ∧ ∀ k : ℕ,
      (∀ i, ‖rateScore q.1 q.2 k i‖ ≤ B*(k+1:ℝ)) ∧
      (∀ i j, ‖rateHessian q k i j‖ ≤ B*(k+1:ℝ)^2) ∧
      (∀ i j l, ‖rateThird q k i j l‖ ≤ B*(k+1:ℝ)^3) := by
  let a := cutoff t
  let θ := 1/ρ
  have ha : 0 < a := (cutoff_valid t ht).1
  have hb : a < 1 := (cutoff_valid t ht).2
  have hθ : 0 < θ := one_div_pos.mpr hρ
  obtain ⟨C,hC,bC⟩ := probability_tensors_locally_bounded a θ ha hb hθ
  let E := C+3*C^2+2*C^3+1
  have E0 : 0 < E := by dsimp [E]; positivity
  have cE : C ≤ E := by dsimp [E]; nlinarith [sq_nonneg C,pow_nonneg hC.le 3]
  have c2E : C+C^2 ≤ E := by dsimp [E]; nlinarith [sq_nonneg C,pow_nonneg hC.le 3]
  have c3E : C+3*C^2+2*C^3 ≤ E := by dsimp [E]; linarith
  have s1 : ContinuousAt coordinateScale (t,ρ) := continuousAt_pi.mpr (fun i => (coordinate_scale_contDiffAt 0 t ρ hρ i).1.continuousAt)
  have s2 : ContinuousAt coordinateScale2 (t,ρ) := continuousAt_pi.mpr (fun i => (coordinate_scale_contDiffAt 0 t ρ hρ i).2.1.continuousAt)
  have s3 : ContinuousAt coordinateScale3 (t,ρ) := continuousAt_pi.mpr (fun i => (coordinate_scale_contDiffAt 0 t ρ hρ i).2.2.continuousAt)
  let D := E+‖coordinateScale (t,ρ)‖+‖coordinateScale2 (t,ρ)‖+‖coordinateScale3 (t,ρ)‖+2
  have d1 : 1 ≤ D := by dsimp [D]; linarith [norm_nonneg (coordinateScale (t,ρ)),norm_nonneg (coordinateScale2 (t,ρ)),norm_nonneg (coordinateScale3 (t,ρ))]
  have ED : E ≤ D := by dsimp [D]; linarith [norm_nonneg (coordinateScale (t,ρ)),norm_nonneg (coordinateScale2 (t,ρ)),norm_nonneg (coordinateScale3 (t,ρ))]
  have ev1 : ∀ᶠ q in nhds (t,ρ), ‖coordinateScale q‖ < ‖coordinateScale (t,ρ)‖+1 :=
    s1.norm.eventually (Iio_mem_nhds (by linarith))
  have ev2 : ∀ᶠ q in nhds (t,ρ), ‖coordinateScale2 q‖ < ‖coordinateScale2 (t,ρ)‖+1 :=
    s2.norm.eventually (Iio_mem_nhds (by linarith))
  have ev3 : ∀ᶠ q in nhds (t,ρ), ‖coordinateScale3 q‖ < ‖coordinateScale3 (t,ρ)‖+1 :=
    s3.norm.eventually (Iio_mem_nhds (by linarith))
  have rawN : Set.Icc (a/2) ((a+1)/2) ×ˢ Set.Icc (θ/2) (θ+1) ∈ nhds (a,θ) :=
    prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) (Icc_mem_nhds (by linarith) (by linarith))
  have evRaw : ∀ᶠ q in nhds (t,ρ), parameterCoordinates q ∈ Set.Icc (a/2) ((a+1)/2) ×ˢ Set.Icc (θ/2) (θ+1) :=
    (parameter_coordinates_contDiffAt 0 t ρ hρ).continuousAt.eventually rawN
  let B := D^2+2*D^3+5*D^4+1
  have D0 : 0 < D := zero_lt_one.trans_le d1
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  filter_upwards [ev1,ev2,ev3,evRaw,prod_mem_nhds (Ioi_mem_nhds ht) (Ioi_mem_nhds hρ)] with q h1 h2 h3 hraw hq
  refine ⟨hq.1,hq.2,fun k => ?_⟩
  have bs1 (i) : ‖coordinateScale q i‖ ≤ D := (norm_le_pi_norm _ i).trans (by
    dsimp [D]; linarith [norm_nonneg (coordinateScale2 (t,ρ)),norm_nonneg (coordinateScale3 (t,ρ))])
  have bs2 (i) : ‖coordinateScale2 q i‖ ≤ D := (norm_le_pi_norm _ i).trans (by
    dsimp [D]; linarith [norm_nonneg (coordinateScale (t,ρ)),norm_nonneg (coordinateScale3 (t,ρ))])
  have bs3 (i) : ‖coordinateScale3 q i‖ ≤ D := (norm_le_pi_norm _ i).trans (by
    dsimp [D]; linarith [norm_nonneg (coordinateScale (t,ρ)),norm_nonneg (coordinateScale2 (t,ρ))])
  have raw := bC (parameterCoordinates q) hraw k
  have bp (i) : ‖logPartial (parameterCoordinates q) k i‖ ≤ C*(k+1:ℝ) := raw.1 i
  have bl1 (i) : ‖logPartial (parameterCoordinates q) k i‖ ≤ D*(k+1:ℝ) :=
    (bp i).trans (mul_le_mul_of_nonneg_right (cE.trans ED) (by positivity))
  have bl2 (i j) := polynomial_bound_extend k 2
    (log_second_polynomial_bound (parameterCoordinates q) k C hC.le bp raw.2.1 i j) (c2E.trans ED)
  have bl3 (i j l) := polynomial_bound_extend k 3
    (log_third_polynomial_bound (parameterCoordinates q) k C hC.le bp raw.2.1 raw.2.2 i j l) (c3E.trans ED)
  have bounds := rate_tensor_bounds q k D d1 bs1 bs2 bs3 bl1 bl2 bl3
  refine ⟨fun i => ?_,fun i j => ?_,fun i j l => ?_⟩
  · exact (bounds.1 i).trans (mul_le_mul_of_nonneg_right (show D^2 ≤ B by dsimp [B]; nlinarith [pow_nonneg D0.le 3,pow_nonneg D0.le 4]) (by positivity))
  · exact polynomial_bound_extend k 2 (bounds.2.1 i j) (show 2*D^3 ≤ B by dsimp [B]; nlinarith [sq_nonneg D,pow_nonneg D0.le 3,pow_nonneg D0.le 4])
  · exact polynomial_bound_extend k 3 (bounds.2.2 i j l) (show 5*D^4 ≤ B by dsimp [B]; nlinarith [sq_nonneg D,pow_nonneg D0.le 3,pow_nonneg D0.le 4])

end YuleFit
