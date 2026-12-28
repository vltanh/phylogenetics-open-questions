import ReversibleGradME.Global

noncomputable section
open scoped BigOperators

namespace ReversibleGradME

variable {I : Type*} [Fintype I]

theorem normalization_derivative (x h : I → ℝ) (r : I)
    (hs : (∑ i, x i) ≠ 0) :
    HasDerivAt (fun t : ℝ => (x r + t * h r) /
        ((∑ i, x i) + t * ∑ i, h i))
      ((h r * (∑ i, x i) - x r * (∑ i, h i)) / (∑ i, x i) ^ 2) 0 := by
  have hn : HasDerivAt (fun t : ℝ => x r + t * h r) (h r) 0 := by
    exact (hasDerivAt_mul_const (x := (0 : ℝ)) (h r)).const_add (x r)
  have hd : HasDerivAt (fun t : ℝ => (∑ i, x i) + t * ∑ i, h i)
      (∑ i, h i) 0 := by
    exact (hasDerivAt_mul_const (x := (0 : ℝ)) (∑ i, h i)).const_add (∑ i, x i)
  simpa only [zero_mul, add_zero] using hn.fun_div hd (by simpa only [zero_mul, add_zero] using hs)

theorem normalization_pairing (x g h : I → ℝ)
    (hs : (∑ i, x i) ≠ 0) :
    (∑ i, g i * ((h i * (∑ j, x j) - x i * (∑ j, h j)) /
      (∑ j, x j) ^ 2)) =
    ∑ i, ((g i - ∑ j, (x j / (∑ r, x r)) * g j) / (∑ j, x j)) * h i := by
  have hc : (∑ j, (x j / (∑ r, x r)) * g j) =
      (∑ j, x j * g j) / (∑ j, x j) := by
    calc
      _ = ∑ j, (x j * g j) / (∑ r, x r) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := (Finset.sum_div Finset.univ (fun j => x j * g j) (∑ j, x j)).symm
  rw [hc]
  have hl (i : I) :
      g i * ((h i * (∑ j, x j) - x i * (∑ j, h j)) / (∑ j, x j) ^ 2) =
      (g i * h i) / (∑ j, x j) -
      ((x i * g i) * (∑ j, h j)) / (∑ j, x j) ^ 2 := by
    field_simp [hs] <;> ring
  have hr (i : I) :
      ((g i - (∑ j, x j * g j) / (∑ j, x j)) / (∑ j, x j)) * h i =
      (g i * h i) / (∑ j, x j) -
      ((∑ j, x j * g j) * h i) / (∑ j, x j) ^ 2 := by
    field_simp [hs] <;> ring
  simp only [hl, hr, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, ← Finset.mul_sum]

theorem centered_row_dot (w g h : I → ℝ) :
    (∑ i, (g i - ∑ j, w j * g j) * h i) =
      (∑ i, g i * h i) - (∑ j, w j * g j) * ∑ i, h i := by
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]

theorem softmax_row_sum_zero (w g : I → ℝ) (hw : ∑ i, w i = 1) :
    (∑ i, w i * (g i - ∑ j, w j * g j)) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
  ring

theorem log_directional_derivative (c : ℝ) (k : ℕ) (D : Mat (Ix k))
    (p h : Params k) (hp : Reversible k p) (hf : 0 < objective c k D p) :
    HasDerivAt (fun t => Real.log (objective c k D (affine k p h t)))
      (ppair k (reverse k p (eval c k p) D) h / objective c k D p) 0 := by
  have hd := (full_directional_derivative c k D p h hp).log
    (by simpa only [affine_zero] using ne_of_gt hf)
  simpa only [affine_zero] using hd

end ReversibleGradME
