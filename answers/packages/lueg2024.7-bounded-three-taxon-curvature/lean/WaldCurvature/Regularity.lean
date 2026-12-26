import WaldCurvature.Algebra

open Filter
open scoped Topology

namespace WaldCurvature

theorem entryMass_nonneg (A : M) : 0 ≤ entryMass A := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem squareNorm_nonneg (w : V) : 0 ≤ squareNorm w := by
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem coordinate_square_le (w : V) (i : Fin 3) : (w i)^2 ≤ squareNorm w := by
  exact Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)

theorem coordinate_product_le (w : V) (i j : Fin 3) :
    |w i * w j| ≤ squareNorm w := by
  rw [abs_mul]
  have hi := coordinate_square_le w i
  have hj := coordinate_square_le w j
  nlinarith [sq_nonneg (|w i| - |w j|), sq_abs (w i), sq_abs (w j)]

theorem quadratic_bound (A : M) (w : V) :
    |quadratic A w| ≤ entryMass A * squareNorm w := by
  calc
    |quadratic A w| ≤ ∑ i, |∑ j, A i j * (w i * w j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |A i j * (w i * w j)| := by
      exact Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ j, |A i j| * |w i * w j| := by simp_rw [abs_mul]
    _ ≤ ∑ i, ∑ j, |A i j| * squareNorm w := by
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j _
      exact mul_le_mul_of_nonneg_left (coordinate_product_le w i j) (abs_nonneg _)
    _ = entryMass A * squareNorm w := by
      simp [entryMass, Finset.sum_mul]

theorem tensor_error_bounds (x w : V) :
    |quadratic (curvatureMatrix x) w - squareNorm w / 2| ≤
        tensorError x * squareNorm w ∧
    |quadratic (gramMatrix x) w - 4 * squareNorm w| ≤
        tensorError x * squareNorm w := by
  have hR := quadratic_bound (curvatureMatrix x - scalarIdentity (1/2)) w
  have hG := quadratic_bound (gramMatrix x - scalarIdentity 4) w
  rw [quadratic_sub, quadratic_scalar] at hR hG
  have hs := squareNorm_nonneg w
  have hRM := entryMass_nonneg (curvatureMatrix x - scalarIdentity (1/2))
  have hGM := entryMass_nonneg (gramMatrix x - scalarIdentity 4)
  unfold tensorError
  constructor
  · convert le_trans hR (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hGM) hs) using 1 <;> ring
  · exact le_trans hG (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hRM) hs)

/-- A denominator-separated estimate; it is uniform in the direction w. -/
theorem ratio_estimate (N D S η : ℝ) (hS : 0 < S) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hN : |N - S/2| ≤ η*S) (hD : |D - 4*S| ≤ η*S) :
    0 < D ∧ |N/D - 1/8| ≤ η := by
  have hNl := (abs_le.mp hN).1
  have hNu := (abs_le.mp hN).2
  have hDl := (abs_le.mp hD).1
  have hDu := (abs_le.mp hD).2
  have hηS : η*S ≤ S := by
    simpa using mul_le_mul_of_nonneg_right hη1 (le_of_lt hS)
  have hD3 : 3*S ≤ D := by linarith
  have hDpos : 0 < D := by linarith
  have hdiff : |N - D/8| ≤ (9/8)*η*S := by
    apply abs_le.mpr
    constructor <;> linarith
  have hprod : (9/8)*η*S ≤ η*D := by
    nlinarith [mul_nonneg hη (sub_nonneg.mpr hD3), mul_nonneg hη (le_of_lt hS)]
  refine ⟨hDpos, ?_⟩
  have hid : N/D - 1/8 = (N - D/8)/D := by field_simp [ne_of_gt hDpos] <;> ring
  rw [hid, abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos]
  exact hdiff.trans hprod

theorem error_controls_curvature (x w : V) (hw : 0 < squareNorm w)
    (he : tensorError x ≤ 1) :
    0 < quadratic (gramMatrix x) w ∧ |sectional x w - 1/8| ≤ tensorError x := by
  have h := tensor_error_bounds x w
  have hnon : 0 ≤ tensorError x := add_nonneg (entryMass_nonneg _) (entryMass_nonneg _)
  exact ratio_estimate _ _ _ _ hw hnon he h.1 h.2

private theorem inverse_continuous : ContinuousAt inverseCorrelation (0 : V) := by
  have coord (i : Fin 3) : Continuous (fun x : V => x i) := continuous_apply i
  have hdelta : Continuous delta := by
    unfold delta
    exact ((((continuous_const.add (((continuous_const.mul (coord 0)).mul
      (coord 1)).mul (coord 2))).sub ((coord 0).pow 2)).sub
      ((coord 1).pow 2)).sub ((coord 2).pow 2))
  have hnonzero : delta (0 : V) ≠ 0 := by norm_num [delta]
  have hinv : ContinuousAt (fun x : V => (delta x)⁻¹) 0 :=
    hdelta.continuousAt.inv₀ hnonzero
  have diag (i : Fin 3) : Continuous (fun x : V => 1 - (x i)^2) :=
    continuous_const.sub ((coord i).pow 2)
  have off (i j k : Fin 3) : Continuous (fun x : V => x i * x j - x k) :=
    ((coord i).mul (coord j)).sub (coord k)
  have hadj : Continuous (fun x : V =>
      (!![1 - (x 2)^2, x 1 * x 2 - x 0, x 0 * x 2 - x 1;
          x 1 * x 2 - x 0, 1 - (x 1)^2, x 0 * x 1 - x 2;
          x 0 * x 2 - x 1, x 0 * x 1 - x 2, 1 - (x 0)^2] : M)) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first | exact diag _ | exact off _ _ _
  unfold inverseCorrelation
  exact hinv.smul hadj.continuousAt

private theorem inverse_squares_continuous :
    ContinuousAt (fun x : V => inverseCorrelation (squaredCoordinates x)) 0 := by
  have hs : ContinuousAt squaredCoordinates (0 : V) := by
    apply continuousAt_pi'
    intro i
    exact (continuous_apply i).continuousAt.pow 2
  have hz : squaredCoordinates (0 : V) = 0 := by
    ext i
    simp [squaredCoordinates]
  exact inverse_continuous.comp_of_eq hs hz

private theorem trace_continuous : Continuous (Matrix.trace : M → ℝ) :=
  continuous_id.matrix_trace

private theorem metric_continuous (u v : V) :
    ContinuousAt (fun x : V => metric x u v) 0 := by
  unfold metric
  exact trace_continuous.continuousAt.comp'
    (((inverse_continuous.mul continuousAt_const).mul inverse_continuous).mul continuousAt_const)

private theorem normal_pair_continuous (u v : V) (i : Fin 3) :
    ContinuousAt (fun x : V => normalPair x u v i) 0 := by
  unfold normalPair diagonal
  exact (continuous_apply_apply i i).continuousAt.comp'
    ((continuousAt_const.mul inverse_continuous).mul continuousAt_const)

private theorem curvature_numerator_continuous (u v : V) :
    ContinuousAt (fun x : V => curvatureNumerator x u v) 0 := by
  let mixed (u v : V) (x : V) :=
    inverseCorrelation x * tangent u * inverseCorrelation x * tangent v
  have hm (u v : V) : ContinuousAt (mixed u v) 0 :=
    ((inverse_continuous.mul continuousAt_const).mul inverse_continuous).mul continuousAt_const
  have hc := (hm u v).sub (hm v u)
  have ht := (trace_continuous.continuousAt.comp' (hc.mul hc)).div_const 4
  have hn (u₁ v₁ u₂ v₂ : V) :
      ContinuousAt (fun x : V => normalInner x (normalPair x u₁ v₁) (normalPair x u₂ v₂)) 0 := by
    have hi (i j : Fin 3) :
        ContinuousAt (fun x : V => inverseCorrelation (squaredCoordinates x) i j) 0 :=
      (continuous_apply_apply i j).continuousAt.comp' inverse_squares_continuous
    have hp (u v : V) (i : Fin 3) :
        ContinuousAt (fun x : V => normalPair x u v i) 0 := normal_pair_continuous u v i
    simp only [normalInner, dot, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    fun_prop
  exact (ht.add (hn u u v v)).sub (hn u v u v)

private theorem bivector_entries_continuous (f : V → V → V → ℝ)
    (hf : ∀ u v : V, ContinuousAt (fun x : V => f x u v) 0) (i j : Fin 3) :
    ContinuousAt (fun x : V => bivectorMatrix (f x) i j) 0 := by
  fin_cases i <;> fin_cases j <;> simp [bivectorMatrix] <;> fun_prop

@[fun_prop] theorem curvature_entries_continuous (i j : Fin 3) :
    ContinuousAt (fun x : V => curvatureMatrix x i j) 0 :=
  bivector_entries_continuous curvatureNumerator curvature_numerator_continuous i j

@[fun_prop] theorem gram_entries_continuous (i j : Fin 3) :
    ContinuousAt (fun x : V => gramMatrix x i j) 0 := by
  apply bivector_entries_continuous gram
  intro u v
  exact ((metric_continuous u u).mul (metric_continuous v v)).sub ((metric_continuous u v).pow 2)

theorem tensorError_continuous : ContinuousAt tensorError 0 := by
  change ContinuousAt (fun x : V => tensorError x) 0
  simp only [tensorError, entryMass, Fin.sum_univ_succ, Matrix.sub_apply]
  fun_prop

theorem tensorError_zero : tensorError 0 = 0 := by
  simp [tensorError, tensors_at_independence.1, tensors_at_independence.2, entryMass]

section
attribute [local irreducible] tensorError sectional curvatureMatrix gramMatrix quadratic squareNorm

/-- Uniform limit over all tangent two-planes and approaches. -/
theorem uniform_eighth_limit (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : V in 𝓝 0, ∀ w : V, 0 < squareNorm w →
      0 < quadratic (gramMatrix x) w ∧ |sectional x w - 1/8| < ε := by
  have hmin : tensorError 0 < min ε 1 := by
    rw [tensorError_zero]
    exact lt_min hε (by norm_num)
  have hnear : ∀ᶠ x : V in 𝓝 (0 : V), tensorError x < min ε 1 :=
    ContinuousAt.eventually_lt (f := tensorError) (g := fun _ : V => min ε 1)
      tensorError_continuous continuousAt_const hmin
  refine hnear.mono ?_
  intro x hx w hw
  have he1 : tensorError x ≤ 1 := le_of_lt (lt_of_lt_of_le hx (min_le_right _ _))
  have heε : tensorError x < ε := lt_of_lt_of_le hx (min_le_left _ _)
  have h := error_controls_curvature x w hw he1
  exact ⟨h.1, lt_of_le_of_lt h.2 heε⟩

private theorem bounds_of_close_to_eighth (y : ℝ) (hy : |y - 1/8| < 1/8) :
    0 < y ∧ y < 1/4 := by
  obtain ⟨h_lower, h_upper⟩ := abs_lt.mp hy
  constructor <;> linarith only [h_lower, h_upper]

theorem eventually_positive_bounded :
    ∀ᶠ x : V in 𝓝 0, ∀ w : V, 0 < squareNorm w →
      0 < sectional x w ∧ sectional x w < 1/4 := by
  exact (uniform_eighth_limit (1/8) (by norm_num)).mono
    (fun x hx w hw => bounds_of_close_to_eighth (sectional x w) (hx w hw).2)

end

end WaldCurvature
