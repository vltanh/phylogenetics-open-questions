import CherryCorrection.Defs

namespace CherryCorrection

section Ring
variable {K : Type*} [CommRing K]

theorem source_quadratics_eq (c : K) (F : Spectrum K) :
    sourceQuadratics c F = original c F := by
  ext i
  fin_cases i <;>
    simp [sourceQuadratics, flat, original, rowMinor, colMinor, rowA, rowB, colA, colB] <;>
    ring

theorem row_syzygy (c : K) (F : Spectrum K) (i j : Fin 4) :
    rowA F 0 * rowMinor c F i j =
      rowA F i * rowMinor c F 0 j - rowA F j * rowMinor c F 0 i := by
  unfold rowMinor
  ring

theorem col_syzygy (c : K) (F : Spectrum K) (i j : Fin 4) :
    colA F 0 * colMinor c F i j =
      colA F i * colMinor c F 0 j - colA F j * colMinor c F 0 i := by
  unfold colMinor
  ring

theorem crossing_syzygy (c : K) (F : Spectrum K) :
    c * rowA F 0 * colMinor c F 0 3 =
      colB c F 0 * residuals c F 0 -
      (colB c F 0 - (c-1)*colA F 0) * residuals c F 1 -
      rowB c F 0 * residuals c F 2 +
      (rowB c F 0 - (c-1)*rowA F 0) * residuals c F 3 +
      c * colA F 0 * residuals c F 4 := by
  simp [residuals, rowMinor, colMinor, rowA, rowB, colA, colB]
  ring

theorem rowA_tensor (c a b d e : K) (H : Fin 2 → Fin 2 → K) (i : Fin 4) :
    rowA (tensor c a b d e H) i =
      (e-d) * ((H 0 0-c*H 0 1)*pair c a b 0 i +
        (H 1 0-c*H 1 1)*pair c a b 1 i) := by
  simp [rowA, tensor, pair, transition]
  ring

theorem rowB_tensor (c a b d e : K) (H : Fin 2 → Fin 2 → K) (i : Fin 4) :
    rowB c (tensor c a b d e H) i =
      (1-e-c*d) * ((H 0 0-c*H 0 1)*pair c a b 0 i +
        (H 1 0-c*H 1 1)*pair c a b 1 i) := by
  simp [rowB, tensor, pair, transition]
  ring

theorem colA_tensor (c a b d e : K) (H : Fin 2 → Fin 2 → K) (j : Fin 4) :
    colA (tensor c a b d e H) j =
      (b-a) * ((H 0 0-c*H 1 0)*pair c d e 0 j +
        (H 0 1-c*H 1 1)*pair c d e 1 j) := by
  simp [colA, tensor, pair, transition]
  ring

theorem colB_tensor (c a b d e : K) (H : Fin 2 → Fin 2 → K) (j : Fin 4) :
    colB c (tensor c a b d e H) j =
      (1-b-c*a) * ((H 0 0-c*H 1 0)*pair c d e 0 j +
        (H 0 1-c*H 1 1)*pair c d e 1 j) := by
  simp [colB, tensor, pair, transition]
  ring

theorem tensor_cherry_invariants (c a b d e : K) (H : Fin 2 → Fin 2 → K) :
    AllCherryMinors c (tensor c a b d e H) := by
  constructor
  · intro i j
    simp only [rowMinor, rowA_tensor, rowB_tensor]
    ring
  · intro i j
    simp only [colMinor, colA_tensor, colB_tensor]
    ring

theorem source_model_cherry_invariants (c p a b u v w z : K) :
    AllCherryMinors c (sourceModel c p a b u v w z) :=
  tensor_cherry_invariants c u v w z (latent c p a b)

theorem residuals_scaled (c s : K) (F : Spectrum K) :
    residuals c (scaled s F) = fun k => s^2 * residuals c F k := by
  ext k
  fin_cases k <;>
    simp [residuals, scaled, rowMinor, colMinor, rowA, rowB, colA, colB] <;> ring

theorem residuals_bump (c t : K) (F : Spectrum K) (i j : Fin 5) :
    residuals c (bump F (pivot i) t) j =
      residuals c F j + t * pivotJacobian c F i j := by
  fin_cases i <;> fin_cases j <;>
    simp [residuals, bump, pivot, pivotJacobian, rowMinor, colMinor, rowA, rowB, colA, colB] <;>
    ring

theorem total_bump (F : Spectrum K) (v : Pattern) (t : K) :
    total (bump F v t) = total F + t := by
  rcases v with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [total, bump, Fin.sum_univ_succ] <;> ring

theorem total_scaled (s : K) (F : Spectrum K) :
    total (scaled s F) = s * total F := by
  simp [total, scaled, Finset.mul_sum]

end Ring

section Domain
variable {K : Type*} [CommRing K] [IsDomain K]

theorem five_equations_iff (c : K) (F : Spectrum K) (h : InChart c F) :
    AllCherryMinors c F ↔ ∀ k, residuals c F k = 0 := by
  rcases h with ⟨hc,hA,hD⟩
  constructor
  · rintro ⟨hR,hC⟩ k
    fin_cases k <;> simp [residuals, hR, hC]
  · intro hq
    have hR : ∀ j, rowMinor c F 0 j = 0 := by
      intro j
      fin_cases j
      · change rowMinor c F 0 0 = 0
        unfold rowMinor
        ring
      · simpa [residuals] using hq 0
      · simpa [residuals] using hq 1
      · simpa [residuals] using hq 4
    have hC : ∀ j, colMinor c F 0 j = 0 := by
      intro j
      fin_cases j
      · change colMinor c F 0 0 = 0
        unfold colMinor
        ring
      · simpa [residuals] using hq 2
      · simpa [residuals] using hq 3
      · have heq : (c * rowA F 0) * colMinor c F 0 3 = 0 := by
          rw [crossing_syzygy]
          simp [hq]
        exact (mul_eq_zero.mp heq).resolve_left (mul_ne_zero hc hA)
    constructor
    · intro i j
      have hz : rowA F 0 * rowMinor c F i j = 0 := by
        rw [row_syzygy]
        simp [hR]
      exact (mul_eq_zero.mp hz).resolve_left hA
    · intro i j
      have hz : colA F 0 * colMinor c F i j = 0 := by
        rw [col_syzygy]
        simp [hC]
      exact (mul_eq_zero.mp hz).resolve_left hD

end Domain

section Field
variable {K : Type*} [Field K]

theorem completion_frame (c : K) (F : Spectrum K) (y : Fin 5 → K) :
    frame (complete c F y) = frame F := by
  ext i
  fin_cases i <;> simp [frame, complete]

theorem completion_residuals (c : K) (F : Spectrum K) (h : InChart c F)
    (y : Fin 5 → K) : residuals c (complete c F y) = y := by
  rcases h with ⟨hc,hA,hD⟩
  dsimp [rowA, colA] at hA hD
  ext k
  fin_cases k <;>
    simp [complete, residuals, rowMinor, colMinor, rowA, rowB, colA, colB] <;>
    field_simp [hc, hA, hD] <;> ring

theorem completion_self (c : K) (F : Spectrum K) (h : InChart c F) :
    complete c F (residuals c F) = F := by
  rcases h with ⟨hc,hA,hD⟩
  dsimp [rowA, colA] at hA hD
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complete, residuals, rowMinor, colMinor, rowA, rowB, colA, colB] <;>
    field_simp [hc, hA, hD] <;> ring

theorem section_residuals (c : K) (hc : c ≠ 0) (hc1 : c+1 ≠ 0) (y : Fin 5 → K) :
    residuals c (sectionPoint c y) = y := by
  ext k
  fin_cases k <;>
    simp [sectionPoint, residuals, rowMinor, colMinor, rowA, rowB, colA, colB] <;>
    field_simp [hc, hc1] <;> ring

theorem section_normalized (c : K) (hc : c ≠ 0) (hc1 : c+1 ≠ 0)
    (y : Fin 5 → K) : total (sectionPoint c y) = 1 := by
  simp [sectionPoint, total, Fin.sum_univ_succ]
  field_simp [hc, hc1]
  ring

theorem no_polynomial_relation [Infinite K] (c : K) (hc : c ≠ 0)
    (hc1 : c+1 ≠ 0) (P : MvPolynomial (Fin 5) K)
    (hP : ∀ F : Spectrum K, total F = 1 → MvPolynomial.eval (residuals c F) P = 0) :
    P = 0 := by
  apply MvPolynomial.funext
  intro y
  have hz := hP (sectionPoint c y) (section_normalized c hc hc1 y)
  simpa only [section_residuals c hc hc1 y, map_zero] using hz

theorem normalized_bump_residuals (c t : K) (F : Spectrum K) (i j : Fin 5) :
    residuals c (normalizedBump F (pivot i) t) j =
      (1/(1+t))^2 * (residuals c F j + t * pivotJacobian c F i j) := by
  simp only [normalizedBump, residuals_scaled, residuals_bump]

theorem normalized_bump_total (t : K) (ht : 1+t ≠ 0)
    (F : Spectrum K) (hF : total F = 1) (v : Pattern) :
    total (normalizedBump F v t) = 1 := by
  rw [normalizedBump, total_scaled, total_bump, hF]
  field_simp

end Field

end CherryCorrection
