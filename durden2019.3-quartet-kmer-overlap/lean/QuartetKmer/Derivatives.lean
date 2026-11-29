import QuartetKmer.Certificates

/-! Explicit strict derivatives at the common star point. -/
noncomputable section
namespace QuartetKmer

private def coordinate (i : Fin 6) : E →L[ℝ] ℝ := ContinuousLinearMap.proj i

private def edgeProduct (cross : Bool) (i j : Fin 6) (p : E) : ℝ :=
  p i * p j * (if cross then 1-p 4 else 1)

private def edgeDerivative (cross : Bool) (i j : Fin 6) : E →L[ℝ] ℝ :=
  star i • coordinate j + star j • coordinate i -
    (if cross then (star i * star j) • coordinate 4 else 0)

private theorem edge_hasStrictFDerivAt (cross : Bool) (i j : Fin 6) :
    HasStrictFDerivAt (edgeProduct cross i j) (edgeDerivative cross i j) star := by
  have h := (hasStrictFDerivAt_apply (𝕜 := ℝ) i star).mul
    (hasStrictFDerivAt_apply (𝕜 := ℝ) j star)
  cases cross with
  | false => simpa [edgeProduct, edgeDerivative, coordinate] using h
  | true =>
    have hh := h.mul ((hasStrictFDerivAt_apply (𝕜 := ℝ) (4 : Fin 6) star).const_sub 1)
    convert hh using 1
    · ext p; simp [edgeProduct]
    · ext v
      simp [edgeDerivative, coordinate, star]
      ring

private theorem signal_hasStrictFDerivAt
    {X : E → ℝ} {X' : E →L[ℝ] ℝ} (hX : HasStrictFDerivAt X X' star) :
    HasStrictFDerivAt (fun p => signal (p 5) (X p))
      ((3+6*X star) • X' - (3/2*X star + 2*(X star)^2) • coordinate 5) star := by
  have hs := hasStrictFDerivAt_apply (𝕜 := ℝ) (5 : Fin 6) star
  have hd1 := (hasStrictFDerivAt_const star (1 : ℝ)).add hs
  have hd2 := (hasStrictFDerivAt_const star (1 : ℝ)).add (hs.const_mul 2)
  have hi1 := (hasStrictDerivAt_inv (show (1 : ℝ)+star 5 ≠ 0 by norm_num [star])).comp_hasStrictFDerivAt star hd1
  have hi2 := (hasStrictDerivAt_inv (show (1 : ℝ)+2*star 5 ≠ 0 by norm_num [star])).comp_hasStrictFDerivAt star hd2
  have H := ((hX.const_mul 6).mul hi1).add (((hX.mul hX).const_mul 9).mul hi2)
  convert H using 1
  · ext p; simp [signal, div_eq_mul_inv, pow_two, Function.comp_def]
  · ext v
    simp [star, coordinate]
    ring

theorem chart12_hasStrictFDerivAt :
    HasStrictFDerivAt chart12 (equivalence12 : E →L[ℝ] E) star := by
  apply hasStrictFDerivAt_pi'.2
  intro k
  fin_cases k
  · have H := signal_hasStrictFDerivAt (edge_hasStrictFDerivAt false 0 1)
    convert H using 1
    · ext p; simp [chart12, path12, edgeProduct]
    · ext v
      change (equivalence12 v) 0 = _
      simp [equivalence12_apply, jac12, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ, edgeDerivative, edgeProduct, coordinate, star]
      ring
  · have H := signal_hasStrictFDerivAt (edge_hasStrictFDerivAt true 0 2)
    convert H using 1
    · ext p; simp [chart12, path12, edgeProduct]
    · ext v
      change (equivalence12 v) 1 = _
      simp [equivalence12_apply, jac12, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ, edgeDerivative, edgeProduct, coordinate, star]
      ring
  · have H := signal_hasStrictFDerivAt (edge_hasStrictFDerivAt true 0 3)
    convert H using 1
    · ext p; simp [chart12, path12, edgeProduct]
    · ext v
      change (equivalence12 v) 2 = _
      simp [equivalence12_apply, jac12, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ, edgeDerivative, edgeProduct, coordinate, star]
      ring
  · have H := signal_hasStrictFDerivAt (edge_hasStrictFDerivAt true 1 2)
    convert H using 1
    · ext p; simp [chart12, path12, edgeProduct]
    · ext v
      change (equivalence12 v) 3 = _
      simp [equivalence12_apply, jac12, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ, edgeDerivative, edgeProduct, coordinate, star]
      ring
  · have H := signal_hasStrictFDerivAt (edge_hasStrictFDerivAt true 1 3)
    convert H using 1
    · ext p; simp [chart12, path12, edgeProduct]
    · ext v
      change (equivalence12 v) 4 = _
      simp [equivalence12_apply, jac12, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ, edgeDerivative, edgeProduct, coordinate, star]
      ring
  · have H := signal_hasStrictFDerivAt (edge_hasStrictFDerivAt false 2 3)
    convert H using 1
    · ext p; simp [chart12, path12, edgeProduct]
    · ext v
      change (equivalence12 v) 5 = _
      simp [equivalence12_apply, jac12, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ, edgeDerivative, edgeProduct, coordinate, star]
      ring
theorem chart14_hasStrictFDerivAt :
    HasStrictFDerivAt chart14 (equivalence14 : E →L[ℝ] E) star := by
  apply hasStrictFDerivAt_pi'.2
  intro k
  fin_cases k
  · have H := signal_hasStrictFDerivAt (edge_hasStrictFDerivAt true 0 1)
    convert H using 1
    · ext p; simp [chart14, path14, edgeProduct]
    · ext v
      change (equivalence14 v) 0 = _
      simp [equivalence14_apply, jac14, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ, edgeDerivative, edgeProduct, coordinate, star]
      ring
  · have H := signal_hasStrictFDerivAt (edge_hasStrictFDerivAt true 0 2)
    convert H using 1
    · ext p; simp [chart14, path14, edgeProduct]
    · ext v
      change (equivalence14 v) 1 = _
      simp [equivalence14_apply, jac14, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ, edgeDerivative, edgeProduct, coordinate, star]
      ring
  · have H := signal_hasStrictFDerivAt (edge_hasStrictFDerivAt false 0 3)
    convert H using 1
    · ext p; simp [chart14, path14, edgeProduct]
    · ext v
      change (equivalence14 v) 2 = _
      simp [equivalence14_apply, jac14, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ, edgeDerivative, edgeProduct, coordinate, star]
      ring
  · have H := signal_hasStrictFDerivAt (edge_hasStrictFDerivAt false 1 2)
    convert H using 1
    · ext p; simp [chart14, path14, edgeProduct]
    · ext v
      change (equivalence14 v) 3 = _
      simp [equivalence14_apply, jac14, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ, edgeDerivative, edgeProduct, coordinate, star]
      ring
  · have H := signal_hasStrictFDerivAt (edge_hasStrictFDerivAt true 1 3)
    convert H using 1
    · ext p; simp [chart14, path14, edgeProduct]
    · ext v
      change (equivalence14 v) 4 = _
      simp [equivalence14_apply, jac14, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ, edgeDerivative, edgeProduct, coordinate, star]
      ring
  · have H := signal_hasStrictFDerivAt (edge_hasStrictFDerivAt true 2 3)
    convert H using 1
    · ext p; simp [chart14, path14, edgeProduct]
    · ext v
      change (equivalence14 v) 5 = _
      simp [equivalence14_apply, jac14, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ, edgeDerivative, edgeProduct, coordinate, star]
      ring

end QuartetKmer
