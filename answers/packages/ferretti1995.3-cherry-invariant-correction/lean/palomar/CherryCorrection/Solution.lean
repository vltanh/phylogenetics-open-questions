import CherryCorrection.Main

/-! Solution proofs for the registered statements. -/

namespace CherryCorrectionChallenge

open CherryCorrection

section RelationsField
variable {K : Type*} [Field K]

theorem global_coordinates (c : K) (hc : c ≠ 0) (u : Fin 16 → K) :
    cherryCoordinates c (fromCherryCoordinates c u) = u := by
  exact CherryCorrection.global_coordinates (c := c) (hc := hc) (u := u)

theorem global_spectrum (c : K) (hc : c ≠ 0) (F : Spectrum K) :
    fromCherryCoordinates c (cherryCoordinates c F) = F := by
  exact CherryCorrection.global_spectrum (c := c) (hc := hc) (F := F)

theorem global_quadratics (c : K) (F : Spectrum K) (u : Fin 16 → K)
    (hu : u = cherryCoordinates c F) :
    sourceQuadratics c F = ![u 0*u 7-u 1*u 4, u 0*u 8-u 1*u 5,
      u 2*u 9-u 3*u 6, u 2*u 10-u 3*(u 6-u 4+u 5)] := by
  exact CherryCorrection.global_quadratics (c := c) (F := F) (u := u) (hu := hu)

theorem source_pivot_nonzero (c : K) :
    qPolynomial c 0 ≠ 0 := by
  exact CherryCorrection.source_pivot_nonzero (c := c)

theorem rational_relation_iff (Q₁ Q₂ Q₃ Q₄ a b d e : K) (h : Q₁ ≠ 0) :
    a*Q₁ + b*Q₂ + d*Q₃ + e*Q₄ = 0 ↔
    a = -(b*(Q₂/Q₁) + d*(Q₃/Q₁) + e*(Q₄/Q₁)) := by
  exact CherryCorrection.rational_relation_iff (Q₁ := Q₁) (Q₂ := Q₂) (Q₃ := Q₃) (Q₄ := Q₄) (a := a) (b := b) (d := d) (e := e) (h := h)

end RelationsField

section AlgebraRing
variable {K : Type*} [CommRing K]

theorem source_quadratics_eq (c : K) (F : Spectrum K) :
    sourceQuadratics c F = original c F := by
  exact CherryCorrection.source_quadratics_eq (c := c) (F := F)

theorem row_syzygy (c : K) (F : Spectrum K) (i j : Fin 4) :
    rowA F 0 * rowMinor c F i j =
      rowA F i * rowMinor c F 0 j - rowA F j * rowMinor c F 0 i := by
  exact CherryCorrection.row_syzygy (c := c) (F := F) (i := i) (j := j)

theorem col_syzygy (c : K) (F : Spectrum K) (i j : Fin 4) :
    colA F 0 * colMinor c F i j =
      colA F i * colMinor c F 0 j - colA F j * colMinor c F 0 i := by
  exact CherryCorrection.col_syzygy (c := c) (F := F) (i := i) (j := j)

theorem crossing_syzygy (c : K) (F : Spectrum K) :
    c * rowA F 0 * colMinor c F 0 3 =
      colB c F 0 * residuals c F 0 -
      (colB c F 0 - (c-1)*colA F 0) * residuals c F 1 -
      rowB c F 0 * residuals c F 2 +
      (rowB c F 0 - (c-1)*rowA F 0) * residuals c F 3 +
      c * colA F 0 * residuals c F 4 := by
  exact CherryCorrection.crossing_syzygy (c := c) (F := F)

theorem tensor_cherry_invariants (c a b d e : K) (H : Fin 2 → Fin 2 → K) :
    AllCherryMinors c (tensor c a b d e H) := by
  exact CherryCorrection.tensor_cherry_invariants (c := c) (a := a) (b := b) (d := d) (e := e) (H := H)

theorem source_model_cherry_invariants (c p a b u v w z : K) :
    AllCherryMinors c (sourceModel c p a b u v w z) := by
  exact CherryCorrection.source_model_cherry_invariants (c := c) (p := p) (a := a) (b := b) (u := u) (v := v) (w := w) (z := z)

end AlgebraRing

section AlgebraDomain
variable {K : Type*} [CommRing K] [IsDomain K]

theorem five_equations_iff (c : K) (F : Spectrum K) (h : InChart c F) :
    AllCherryMinors c F ↔ ∀ k, residuals c F k = 0 := by
  exact CherryCorrection.five_equations_iff (c := c) (F := F) (h := h)

end AlgebraDomain

section AlgebraField
variable {K : Type*} [Field K]

theorem completion_frame (c : K) (F : Spectrum K) (y : Fin 5 → K) :
    frame (complete c F y) = frame F := by
  exact CherryCorrection.completion_frame (c := c) (F := F) (y := y)

theorem completion_residuals (c : K) (F : Spectrum K) (h : InChart c F)
    (y : Fin 5 → K) : residuals c (complete c F y) = y := by
  exact CherryCorrection.completion_residuals (c := c) (F := F) (h := h) (y := y)

theorem completion_self (c : K) (F : Spectrum K) (h : InChart c F) :
    complete c F (residuals c F) = F := by
  exact CherryCorrection.completion_self (c := c) (F := F) (h := h)

theorem section_residuals (c : K) (hc : c ≠ 0) (hc1 : c+1 ≠ 0) (y : Fin 5 → K) :
    residuals c (sectionPoint c y) = y := by
  exact CherryCorrection.section_residuals (c := c) (hc := hc) (hc1 := hc1) (y := y)

theorem section_normalized (c : K) (hc : c ≠ 0) (hc1 : c+1 ≠ 0)
    (y : Fin 5 → K) : total (sectionPoint c y) = 1 := by
  exact CherryCorrection.section_normalized (c := c) (hc := hc) (hc1 := hc1) (y := y)

theorem no_polynomial_relation [Infinite K] (c : K) (hc : c ≠ 0)
    (hc1 : c+1 ≠ 0) (P : MvPolynomial (Fin 5) K)
    (hP : ∀ F : Spectrum K, total F = 1 → MvPolynomial.eval (residuals c F) P = 0) :
    P = 0 := by
  exact CherryCorrection.no_polynomial_relation (c := c) (hc := hc) (hc1 := hc1) (P := P) (hP := hP)

theorem normalized_bump_residuals (c t : K) (F : Spectrum K) (i j : Fin 5) :
    residuals c (normalizedBump F (pivot i) t) j =
      (1/(1+t))^2 * (residuals c F j + t * pivotJacobian c F i j) := by
  exact CherryCorrection.normalized_bump_residuals (c := c) (t := t) (F := F) (i := i) (j := j)

end AlgebraField

section MinimalityRing
variable {K : Type*} [CommRing K]

theorem eval_partial_qPolynomial (c : K) (F : Spectrum K) (i j : Fin 5) :
    evalAt F (MvPolynomial.pderiv (pivot i) (qPolynomial c j)) =
      pivotJacobian c F i j := by
  exact CherryCorrection.eval_partial_qPolynomial (c := c) (F := F) (i := i) (j := j)

theorem residual_euler (c : K) (F : Spectrum K) (j : Fin 5) :
    (∑ a, ∑ b, F a b *
      evalAt F (MvPolynomial.pderiv (a,b) (qPolynomial c j))) =
      2 * residuals c F j := by
  exact CherryCorrection.residual_euler (c := c) (F := F) (j := j)

end MinimalityRing

section MinimalityDomain
variable {K : Type*} [CommRing K] [IsDomain K]

theorem syzygy_coefficients_vanish (c : K) (F : Spectrum K) (hchart : InChart c F)
    (hzero : ∀ j, residuals c F j = 0)
    (g : Fin 5 → MvPolynomial Pattern K)
    (hrel : ∑ j, g j * qPolynomial c j = 0) :
    ∀ j, evalAt F (g j) = 0 := by
  exact CherryCorrection.syzygy_coefficients_vanish (c := c) (F := F) (hchart := hchart) (hzero := hzero) (g := g) (hrel := hrel)

theorem normalized_syzygy_coefficients_vanish (c : K) (F : Spectrum K)
    (hchart : InChart c F) (hzero : ∀ j, residuals c F j = 0)
    (hnorm : total F = 1) (g : Fin 5 → MvPolynomial Pattern K)
    (H : MvPolynomial Pattern K)
    (hrel : ∑ j, g j * qPolynomial c j = H * normalizationPolynomial) :
    ∀ j, evalAt F (g j) = 0 := by
  exact CherryCorrection.normalized_syzygy_coefficients_vanish (c := c) (F := F) (hchart := hchart) (hzero := hzero) (hnorm := hnorm) (g := g) (H := H) (hrel := hrel)

theorem no_regular_elimination (c : K) (F : Spectrum K)
    (hchart : InChart c F) (hzero : ∀ j, residuals c F j = 0) (k : Fin 5) :
    ¬ ∃ (H : MvPolynomial Pattern K) (g : Fin 5 → MvPolynomial Pattern K),
      evalAt F H ≠ 0 ∧ g k = 0 ∧
        H * qPolynomial c k = ∑ j, g j * qPolynomial c j := by
  exact CherryCorrection.no_regular_elimination (c := c) (F := F) (hchart := hchart) (hzero := hzero) (k := k)

theorem no_regular_elimination_normalized (c : K) (F : Spectrum K)
    (hchart : InChart c F) (hzero : ∀ j, residuals c F j = 0)
    (hnorm : total F = 1) (k : Fin 5) :
    ¬ ∃ (H T : MvPolynomial Pattern K) (g : Fin 5 → MvPolynomial Pattern K),
      evalAt F H ≠ 0 ∧ g k = 0 ∧
        H * qPolynomial c k = (∑ j, g j * qPolynomial c j) +
          T * normalizationPolynomial := by
  exact CherryCorrection.no_regular_elimination_normalized (c := c) (F := F) (hchart := hchart) (hzero := hzero) (hnorm := hnorm) (k := k)

end MinimalityDomain

section WitnessReal


theorem witness_matches_model (c : ℝ) (hc : c+1 ≠ 0) :
    witness c = sourceModel c (c/(c+1))
      (1/(4*(c+1))) (1/(4*(c+1)))
      (1/(4*(c+1))) (1/(8*(c+1)))
      (1/(4*(c+1))) (1/(8*(c+1))) := by
  exact CherryCorrection.witness_matches_model (c := c) (hc := hc)

theorem witness_parameters (c : ℝ) (hc : 0 < c) :
    (0 < c/(c+1) ∧ c/(c+1) < 1) ∧
    (0 < 1/(4*(c+1)) ∧ 1/(4*(c+1)) < 1/(2*c)) ∧
    (0 < 1/(8*(c+1)) ∧ 1/(8*(c+1)) < 1/(2*c)) := by
  exact CherryCorrection.witness_parameters (c := c) (hc := hc)

theorem witness_normalized (c : ℝ) (hc : 0 < c) : PositiveNormalized (witness c) := by
  exact CherryCorrection.witness_normalized (c := c) (hc := hc)

theorem witness_anchors (c : ℝ) (hc : c+1 ≠ 0) :
    rowA (witness c) 0 = -9*c*(31*c+21)/(4096*(c+1)^3) ∧
    colA (witness c) 0 = -9*c*(31*c+21)/(4096*(c+1)^3) := by
  exact CherryCorrection.witness_anchors (c := c) (hc := hc)

theorem witness_in_chart (c : ℝ) (hc : 0 < c) : InChart c (witness c) := by
  exact CherryCorrection.witness_in_chart (c := c) (hc := hc)

theorem witness_cherry_invariants (c : ℝ) (hc : 0 < c) :
    AllCherryMinors c (witness c) := by
  exact CherryCorrection.witness_cherry_invariants (c := c) (hc := hc)

theorem normalized_bump_distance (F : Spectrum ℝ) (hF : PositiveNormalized F)
    (v : Pattern) (t : ℝ) (ht : 0 < t) (i j : Fin 4) :
    |normalizedBump F v t i j - F i j| < t := by
  exact CherryCorrection.normalized_bump_distance (F := F) (hF := hF) (v := v) (t := t) (ht := ht) (i := i) (j := j)

theorem positive_counterexample_family (c : ℝ) (hc : 0 < c) (t : ℝ) (ht : 0 < t) :
    PositiveNormalized (normalizedBump (witness c) (3,3) t) ∧
    (∀ k, original c (normalizedBump (witness c) (3,3) t) k = 0) ∧
    residuals c (normalizedBump (witness c) (3,3) t) 4 ≠ 0 ∧
    (∀ i j, |normalizedBump (witness c) (3,3) t i j - witness c i j| < t) := by
  exact CherryCorrection.positive_counterexample_family (c := c) (hc := hc) (t := t) (ht := ht)

end WitnessReal

end CherryCorrectionChallenge
