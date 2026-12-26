import CherryCorrection.Minimality

namespace CherryCorrection
section Field
variable {K : Type*} [Field K]

theorem global_coordinates (c : K) (hc : c ≠ 0) (u : Fin 16 → K) :
    cherryCoordinates c (fromCherryCoordinates c u) = u := by
  funext i
  fin_cases i <;>
    simp [cherryCoordinates, fromCherryCoordinates, rowA, rowB, colA, colB] <;>
    field_simp <;> ring

theorem global_spectrum (c : K) (hc : c ≠ 0) (F : Spectrum K) :
    fromCherryCoordinates c (cherryCoordinates c F) = F := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [cherryCoordinates, fromCherryCoordinates, rowA, rowB, colA, colB, hc]

theorem global_quadratics (c : K) (F : Spectrum K) (u : Fin 16 → K)
    (hu : u = cherryCoordinates c F) :
    sourceQuadratics c F = ![u 0*u 7-u 1*u 4, u 0*u 8-u 1*u 5,
      u 2*u 9-u 3*u 6, u 2*u 10-u 3*(u 6-u 4+u 5)] := by
  subst u
  rw [source_quadratics_eq]
  funext i
  fin_cases i <;> simp [cherryCoordinates, original, rowMinor, colMinor, rowA, colA]

theorem source_pivot_nonzero (c : K) :
    qPolynomial c 0 ≠ 0 := by
  let F : Spectrum K := ![![0,1,0,0], ![1,0,0,0], ![0,0,0,0], ![0,0,0,0]]
  intro h
  have he := eval_qPolynomial c F 0
  rw [h, map_zero] at he
  simp [F, residuals, rowMinor, rowA, rowB] at he

theorem rational_relation_iff (Q₁ Q₂ Q₃ Q₄ a b d e : K) (h : Q₁ ≠ 0) :
    a*Q₁ + b*Q₂ + d*Q₃ + e*Q₄ = 0 ↔
    a = -(b*(Q₂/Q₁) + d*(Q₃/Q₁) + e*(Q₄/Q₁)) := by
  field_simp
  constructor <;> intro ha <;> linear_combination ha

end Field
end CherryCorrection
