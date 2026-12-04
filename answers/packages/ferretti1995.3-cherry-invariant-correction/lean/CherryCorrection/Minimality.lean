import CherryCorrection.Algebra

namespace CherryCorrection

section Ring
variable {K : Type*} [CommRing K]

theorem eval_qPolynomial (c : K) (F : Spectrum K) (j : Fin 5) :
    evalAt F (qPolynomial c j) = residuals c F j := by
  fin_cases j <;>
    simp [evalAt, qPolynomial, indeterminates, residuals,
      rowMinor, colMinor, rowA, rowB, colA, colB]

theorem eval_partial_qPolynomial (c : K) (F : Spectrum K) (i j : Fin 5) :
    evalAt F (MvPolynomial.pderiv (pivot i) (qPolynomial c j)) =
      pivotJacobian c F i j := by
  fin_cases i <;> fin_cases j <;>
    simp [evalAt, qPolynomial, indeterminates, residuals, pivot, pivotJacobian,
      rowMinor, colMinor, rowA, rowB, colA, colB,
      MvPolynomial.pderiv_C, MvPolynomial.pderiv_mul, map_sub, map_add] <;> ring

theorem eval_normalizationPolynomial (F : Spectrum K) :
    evalAt F normalizationPolynomial = total F - 1 := by
  simp [evalAt, normalizationPolynomial, total, indeterminates]

theorem eval_partial_normalizationPolynomial (F : Spectrum K) (a b : Fin 4) :
    evalAt F (MvPolynomial.pderiv (a,b) normalizationPolynomial) = 1 := by
  fin_cases a <;> fin_cases b <;>
    simp [evalAt, normalizationPolynomial, total, indeterminates, Fin.sum_univ_succ]

/-- Euler's identity is checked for the actual five degree-two polynomials. -/
theorem residual_euler (c : K) (F : Spectrum K) (j : Fin 5) :
    (∑ a, ∑ b, F a b *
      evalAt F (MvPolynomial.pderiv (a,b) (qPolynomial c j))) =
      2 * residuals c F j := by
  fin_cases j <;>
    simp [Fin.sum_univ_succ, evalAt, qPolynomial, indeterminates, residuals,
      rowMinor, colMinor, rowA, rowB, colA, colB,
      MvPolynomial.pderiv_C, MvPolynomial.pderiv_mul, map_sub, map_add] <;> ring

end Ring

section Domain
variable {K : Type*} [CommRing K] [IsDomain K]

theorem pivot_kernel_zero (c : K) (F : Spectrum K) (hchart : InChart c F)
    (v : Fin 5 → K)
    (hdiff : ∀ i : Fin 5, (∑ j, v j * pivotJacobian c F i j) = 0) :
    ∀ j, v j = 0 := by
  rcases hchart with ⟨hc,hA,hD⟩
  have ha : -c * rowA F 0 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hc) hA
  have hd : -c * colA F 0 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hc) hD
  have h4 : v 4 = 0 := by
    have he : v 4 * (-c * rowA F 0) = 0 := by
      simpa [pivotJacobian, Fin.sum_univ_succ] using hdiff 4
    exact (mul_eq_zero.mp he).resolve_right ha
  have h0 : v 0 = 0 := by
    have he : v 0 * (-c * rowA F 0) = 0 := by
      simpa [pivotJacobian, Fin.sum_univ_succ] using hdiff 0
    exact (mul_eq_zero.mp he).resolve_right ha
  have h1 : v 1 = 0 := by
    have he : v 1 * (-c * rowA F 0) = 0 := by
      simpa [pivotJacobian, Fin.sum_univ_succ] using hdiff 1
    exact (mul_eq_zero.mp he).resolve_right ha
  have h2 : v 2 = 0 := by
    have he : v 2 * (-c * colA F 0) = 0 := by
      simpa [pivotJacobian, Fin.sum_univ_succ, h4] using hdiff 2
    exact (mul_eq_zero.mp he).resolve_right hd
  have h3 : v 3 = 0 := by
    have he : v 3 * (-c * colA F 0) = 0 := by
      simpa [pivotJacobian, Fin.sum_univ_succ, h4] using hdiff 3
    exact (mul_eq_zero.mp he).resolve_right hd
  intro j
  fin_cases j <;> assumption

/-- Every coefficient of a polynomial syzygy vanishes at every chart common zero.
This is the regular-elimination statement, not a denial of Koszul syzygies. -/
theorem syzygy_coefficients_vanish (c : K) (F : Spectrum K) (hchart : InChart c F)
    (hzero : ∀ j, residuals c F j = 0)
    (g : Fin 5 → MvPolynomial Pattern K)
    (hrel : ∑ j, g j * qPolynomial c j = 0) :
    ∀ j, evalAt F (g j) = 0 := by
  apply pivot_kernel_zero c F hchart (fun j => evalAt F (g j))
  intro i
  have he := congrArg
    (fun P : MvPolynomial Pattern K => evalAt F (MvPolynomial.pderiv (pivot i) P)) hrel
  simpa only [map_sum, MvPolynomial.pderiv_mul, map_add, map_mul, map_zero,
    eval_qPolynomial, hzero, mul_zero, zero_add, eval_partial_qPolynomial] using he

/-- The same obstruction in the coordinate ring of the normalized hyperplane.
Euler's identity removes the extra multiplier of the normalization equation. -/
theorem normalized_syzygy_coefficients_vanish (c : K) (F : Spectrum K)
    (hchart : InChart c F) (hzero : ∀ j, residuals c F j = 0)
    (hnorm : total F = 1) (g : Fin 5 → MvPolynomial Pattern K)
    (H : MvPolynomial Pattern K)
    (hrel : ∑ j, g j * qPolynomial c j = H * normalizationPolynomial) :
    ∀ j, evalAt F (g j) = 0 := by
  have hdiff : ∀ a b : Fin 4,
      (∑ j, evalAt F (g j) *
        evalAt F (MvPolynomial.pderiv (a,b) (qPolynomial c j))) = evalAt F H := by
    intro a b
    have he := congrArg
      (fun P : MvPolynomial Pattern K => evalAt F (MvPolynomial.pderiv (a,b) P)) hrel
    simpa only [map_sum, MvPolynomial.pderiv_mul, map_add, map_mul,
      eval_qPolynomial, hzero, mul_zero, zero_add, eval_normalizationPolynomial,
      hnorm, sub_self, eval_partial_normalizationPolynomial, mul_one] using he
  have hsum : (∑ a, ∑ b, F a b * evalAt F H) =
      ∑ j, evalAt F (g j) * (2 * residuals c F j) := by
    calc
      _ = ∑ a, ∑ b, F a b * (∑ j, evalAt F (g j) *
          evalAt F (MvPolynomial.pderiv (a,b) (qPolynomial c j))) := by
            simp_rw [hdiff]
      _ = ∑ a, ∑ j, ∑ b, F a b * (evalAt F (g j) *
          evalAt F (MvPolynomial.pderiv (a,b) (qPolynomial c j))) := by
            simp_rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a ha
            exact Finset.sum_comm
      _ = ∑ j, ∑ a, ∑ b, F a b * (evalAt F (g j) *
          evalAt F (MvPolynomial.pderiv (a,b) (qPolynomial c j))) :=
            Finset.sum_comm
      _ = ∑ j, evalAt F (g j) * (∑ a, ∑ b, F a b *
          evalAt F (MvPolynomial.pderiv (a,b) (qPolynomial c j))) := by
            simp_rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            apply Finset.sum_congr rfl
            intro a ha
            apply Finset.sum_congr rfl
            intro b hb
            ring
      _ = _ := by simp_rw [residual_euler]
  have hH : evalAt F H = 0 := by
    calc
      _ = total F * evalAt F H := by rw [hnorm, one_mul]
      _ = ∑ a, ∑ b, F a b * evalAt F H := by simp [total, Finset.sum_mul]
      _ = ∑ j, evalAt F (g j) * (2 * residuals c F j) := hsum
      _ = 0 := by simp [hzero]
  apply pivot_kernel_zero c F hchart (fun j => evalAt F (g j))
  intro i
  have he := hdiff (pivot i).1 (pivot i).2
  simpa only [Prod.mk.eta, eval_partial_qPolynomial, hH] using he

/-- Even after multiplying one equation by a polynomial nonzero at the model
point, it cannot be expressed using the other four equations. -/
theorem elimination_multiplier_zero (c : K) (F : Spectrum K)
    (hchart : InChart c F) (hzero : ∀ j, residuals c F j = 0)
    (k : Fin 5) (H : MvPolynomial Pattern K) (g : Fin 5 → MvPolynomial Pattern K)
    (hg : g k = 0) (hrel : H * qPolynomial c k = ∑ j, g j * qPolynomial c j) :
    evalAt F H = 0 := by
  classical
  let b : Fin 5 → MvPolynomial Pattern K := fun j => (if j = k then H else 0) - g j
  have hb : ∑ j, b j * qPolynomial c j = 0 := by
    simp only [b, sub_mul, Finset.sum_sub_distrib]
    simp [ite_mul, hrel]
  have hz := syzygy_coefficients_vanish c F hchart hzero b hb k
  simpa [b, hg] using hz

theorem no_regular_elimination (c : K) (F : Spectrum K)
    (hchart : InChart c F) (hzero : ∀ j, residuals c F j = 0) (k : Fin 5) :
    ¬ ∃ (H : MvPolynomial Pattern K) (g : Fin 5 → MvPolynomial Pattern K),
      evalAt F H ≠ 0 ∧ g k = 0 ∧
        H * qPolynomial c k = ∑ j, g j * qPolynomial c j := by
  rintro ⟨H,g,hH,hg,hrel⟩
  exact hH (elimination_multiplier_zero c F hchart hzero k H g hg hrel)

theorem no_regular_elimination_normalized (c : K) (F : Spectrum K)
    (hchart : InChart c F) (hzero : ∀ j, residuals c F j = 0)
    (hnorm : total F = 1) (k : Fin 5) :
    ¬ ∃ (H T : MvPolynomial Pattern K) (g : Fin 5 → MvPolynomial Pattern K),
      evalAt F H ≠ 0 ∧ g k = 0 ∧
        H * qPolynomial c k = (∑ j, g j * qPolynomial c j) +
          T * normalizationPolynomial := by
  classical
  rintro ⟨H,T,g,hH,hg,hrel⟩
  let b : Fin 5 → MvPolynomial Pattern K := fun j => (if j = k then H else 0) - g j
  have hb : ∑ j, b j * qPolynomial c j = T * normalizationPolynomial := by
    calc
      _ = H * qPolynomial c k - ∑ j, g j * qPolynomial c j := by
        simp [b, sub_mul, Finset.sum_sub_distrib, ite_mul]
      _ = T * normalizationPolynomial := by rw [hrel]; ring
  have hz := normalized_syzygy_coefficients_vanish c F hchart hzero hnorm b T hb k
  exact hH (by simpa [b, hg] using hz)

end Domain

end CherryCorrection
