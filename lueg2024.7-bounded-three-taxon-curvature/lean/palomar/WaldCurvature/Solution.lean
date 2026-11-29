import WaldCurvature.Main

open Filter
open scoped Topology
namespace WaldCurvatureChallenge
open WaldCurvature

theorem inverse_certificate (x : V) (h : delta x ≠ 0) :
    correlation x * inverseCorrelation x = 1 ∧
    inverseCorrelation x * correlation x = 1 := by
  exact WaldCurvature.inverse_certificate x h

theorem transmission_jacobian_det (a : V) :
    (transmissionJacobian a).det = -2 * a 0 * a 1 * a 2 := by
  exact WaldCurvature.transmission_jacobian_det a

theorem transmission_square_inverse (a : V)
    (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0) :
    (transmissions a) 0 * (transmissions a) 1 / (transmissions a) 2 = (a 0)^2 ∧
    (transmissions a) 0 * (transmissions a) 2 / (transmissions a) 1 = (a 1)^2 ∧
    (transmissions a) 1 * (transmissions a) 2 / (transmissions a) 0 = (a 2)^2 := by
  exact WaldCurvature.transmission_square_inverse a h0 h1 h2

theorem numerator_wedge (x u v : V) :
    curvatureNumerator x u v = quadratic (curvatureMatrix x) (wedge u v) := by
  exact WaldCurvature.numerator_wedge x u v

theorem gram_wedge (x u v : V) :
    gram x u v = quadratic (gramMatrix x) (wedge u v) := by
  exact WaldCurvature.gram_wedge x u v

theorem every_bivector_simple (w : V) : ∃ u v : V, wedge u v = w := by
  exact WaldCurvature.every_bivector_simple w

theorem tensors_at_independence :
    curvatureMatrix 0 = scalarIdentity (1/2) ∧
    gramMatrix 0 = scalarIdentity 4 := by
  exact WaldCurvature.tensors_at_independence

theorem eighth_at_independence (w : V) (hw : 0 < squareNorm w) :
    sectional 0 w = 1/8 := by
  exact WaldCurvature.eighth_at_independence w hw

theorem uniform_eighth_limit (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : V in 𝓝 0, ∀ w : V, 0 < squareNorm w →
      0 < quadratic (gramMatrix x) w ∧ |sectional x w - 1/8| < ε := by
  exact WaldCurvature.uniform_eighth_limit ε hε

theorem eventually_positive_bounded :
    ∀ᶠ x : V in 𝓝 0, ∀ w : V, 0 < squareNorm w →
      0 < sectional x w ∧ sectional x w < 1/4 := by
  exact WaldCurvature.eventually_positive_bounded

theorem equicorrelation_tensors (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (w : V) :
    quadratic (gramMatrix (equicorrelation r)) w =
      axisGram r * axisPart w + transverseGram r * transversePart w ∧
    quadratic (curvatureMatrix (equicorrelation r)) w =
      lowerCurvature r * axisGram r * axisPart w +
      upperCurvature r * transverseGram r * transversePart w := by
  exact WaldCurvature.equicorrelation_tensors r hr hr1 w

theorem curvature_gap (r : ℝ) (hr : 0 ≤ r) :
    upperCurvature r - lowerCurvature r =
      3*r*(2*r+1)*(3*r^4+2*r^3+2*r^2+1) /
        (2*(r+1)^3*(2*r^2+1)^2) := by
  exact WaldCurvature.curvature_gap r hr

theorem equicorrelation_extrema (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (w : V) (hw : 0 < squareNorm w) :
    lowerCurvature r ≤ sectional (equicorrelation r) w ∧
    sectional (equicorrelation r) w ≤ upperCurvature r := by
  exact WaldCurvature.equicorrelation_extrema r hr hr1 w hw

theorem extrema_attained (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    sectional (equicorrelation r) ![1,-1,1] = lowerCurvature r ∧
    sectional (equicorrelation r) ![1,1,0] = upperCurvature r := by
  exact WaldCurvature.extrema_attained r hr hr1

theorem extrema_limits :
    Filter.Tendsto lowerCurvature (nhds 0) (nhds (1/8)) ∧
    Filter.Tendsto upperCurvature (nhds 0) (nhds (1/8)) := by
  exact WaldCurvature.extrema_limits

theorem path_metric_separates (a b : ℝ) (ha : a^2 ≠ 1) (hb : b^2 ≠ 1) :
    metric (pathCoordinates a b) (pathDirectionA b) (pathDirectionA b) = edgeMetric a ∧
    metric (pathCoordinates a b) (pathDirectionA b) (pathDirectionB a) = 0 ∧
    metric (pathCoordinates a b) (pathDirectionB a) (pathDirectionB a) = edgeMetric b := by
  exact WaldCurvature.path_metric_separates a b ha hb
end WaldCurvatureChallenge
