import WaldCurvature.Defs

namespace WaldCurvature

theorem correlation_det (x : V) : (correlation x).det = delta x := by
  simp [Matrix.det_fin_three, correlation, delta]
  ring

theorem inverse_certificate (x : V) (h : delta x ≠ 0) :
    correlation x * inverseCorrelation x = 1 ∧
    inverseCorrelation x * correlation x = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [correlation, inverseCorrelation, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.one_apply] <;> field_simp [h] <;> simp [delta] <;> ring

theorem transmission_jacobian_det (a : V) :
    (transmissionJacobian a).det = -2 * a 0 * a 1 * a 2 := by
  simp [transmissionJacobian, Matrix.det_fin_three]
  ring

theorem transmission_square_inverse (a : V)
    (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0) :
    (transmissions a) 0 * (transmissions a) 1 / (transmissions a) 2 = (a 0)^2 ∧
    (transmissions a) 0 * (transmissions a) 2 / (transmissions a) 1 = (a 1)^2 ∧
    (transmissions a) 1 * (transmissions a) 2 / (transmissions a) 0 = (a 2)^2 := by
  simp [transmissions]
  constructor
  · field_simp [h0, h1, h2] <;> ring
  constructor <;> field_simp [h0, h1, h2] <;> ring

theorem numerator_wedge (x u v : V) :
    curvatureNumerator x u v = quadratic (curvatureMatrix x) (wedge u v) := by
  simp [curvatureNumerator, quadratic, curvatureMatrix, bivectorMatrix, normalInner,
    normalPair, metric, dot, diagonal, tangent, e, wedge, inverseCorrelation,
    squaredCoordinates, Matrix.trace, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ]
  ring

theorem gram_wedge (x u v : V) :
    gram x u v = quadratic (gramMatrix x) (wedge u v) := by
  simp [gram, quadratic, gramMatrix, bivectorMatrix, metric, tangent, e, wedge,
    Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

theorem every_bivector_simple (w : V) : ∃ u v : V, wedge u v = w := by
  by_cases h0 : w 0 = 0
  · by_cases h1 : w 1 = 0
    · refine ⟨![0,1,0], ![0,0,w 2], ?_⟩
      ext i; fin_cases i <;> simp [wedge, h0, h1]
    · refine ⟨![1,w 2 / w 1,0], ![0,0,w 1], ?_⟩
      ext i; fin_cases i <;> simp [wedge, h0, h1]
  · refine ⟨![1,0,-w 2 / w 0], ![0,w 0,w 1], ?_⟩
    ext i; fin_cases i <;> simp [wedge, h0] <;> field_simp <;> ring

theorem tensors_at_independence :
    curvatureMatrix 0 = scalarIdentity (1/2) ∧
    gramMatrix 0 = scalarIdentity 4 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [curvatureMatrix, gramMatrix, bivectorMatrix, curvatureNumerator, gram,
      metric, normalInner, normalPair, dot, diagonal, tangent, e, inverseCorrelation,
      delta, squaredCoordinates, Matrix.trace, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ, scalarIdentity]

theorem quadratic_scalar (c : ℝ) (w : V) :
    quadratic (scalarIdentity c) w = c * squareNorm w := by
  simp [quadratic, scalarIdentity, squareNorm, Fin.sum_univ_succ]
  ring

theorem quadratic_sub (A B : M) (w : V) :
    quadratic (A - B) w = quadratic A w - quadratic B w := by
  simp [quadratic, Fin.sum_univ_succ]
  ring

theorem eighth_at_independence (w : V) (hw : 0 < squareNorm w) :
    sectional 0 w = 1/8 := by
  rw [sectional, tensors_at_independence.1, tensors_at_independence.2,
    quadratic_scalar, quadratic_scalar]
  field_simp [ne_of_gt hw]
  ring

/-- Every two-dimensional three-taxon grove has this separated metric, up to relabelling. -/
theorem path_metric_separates (a b : ℝ) (ha : a^2 ≠ 1) (hb : b^2 ≠ 1) :
    metric (pathCoordinates a b) (pathDirectionA b) (pathDirectionA b) = edgeMetric a ∧
    metric (pathCoordinates a b) (pathDirectionA b) (pathDirectionB a) = 0 ∧
    metric (pathCoordinates a b) (pathDirectionB a) (pathDirectionB a) = edgeMetric b := by
  have hda : 1-a^2 ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  have hdb : 1-b^2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
  have hd : delta (pathCoordinates a b) = (1-a^2)*(1-b^2) := by
    simp [delta, pathCoordinates]
    ring
  have hdne : delta (pathCoordinates a b) ≠ 0 := by
    rw [hd]
    exact mul_ne_zero hda hdb
  simp only [delta, pathCoordinates, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at hdne
  constructor
  · simp [metric, pathCoordinates, pathDirectionA, tangent, inverseCorrelation,
      edgeMetric, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ, delta]
    field_simp [hda, hdb, hdne] <;> ring
  constructor <;>
    simp [metric, pathCoordinates, pathDirectionA, pathDirectionB, tangent, inverseCorrelation,
      edgeMetric, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ, delta] <;>
    field_simp [hda, hdb, hdne] <;> ring

end WaldCurvature
