import ReversibleGradME.Defs

noncomputable section
open scoped BigOperators

namespace ReversibleGradME

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem collect_pairs (A : Mat I) (h : I → ℝ) :
    (∑ i, ∑ j, A i j * (h i + h j)) =
      ∑ i, h i * ∑ j, (A i j + A j i) := by
  have hs : (∑ i, ∑ j, A i j * h j) = ∑ j, h j * ∑ i, A i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have ht : (∑ i, ∑ j, A i j * h i) = ∑ i, h i * ∑ j, A i j := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    _ = (∑ i, ∑ j, A i j * h i) + (∑ i, ∑ j, A i j * h j) := by
      simp only [mul_add, Finset.sum_add_distrib]
    _ = (∑ i, h i * ∑ j, A i j) + (∑ i, h i * ∑ j, A j i) := by
      rw [ht, hs]
    _ = _ := by simp only [Finset.sum_add_distrib, mul_add]

private theorem fresh_pairing (w h c : I → ℝ) (X H : Mat I) :
    (∑ i, c i * dfresh w X h H i) =
      (∑ i, c i * h i) / 4 +
      (∑ j, h j * ∑ i, c i * X i j) / 2 +
      (∑ i, ∑ j, c i * w j * H i j) / 2 := by
  have hc : (∑ i, ∑ j, c i * (h j * X i j)) =
      ∑ j, h j * ∑ i, c i * X i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hh : (∑ i, ∑ j, c i * (w j * H i j)) =
      ∑ i, ∑ j, c i * w j * H i j := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    (∑ i, c i * dfresh w X h H i) =
        (∑ i, c i * h i) / 4 +
        ((∑ i, ∑ j, c i * (h j * X i j)) +
         (∑ i, ∑ j, c i * (w j * H i j))) / 2 := by
      calc
        _ = ∑ i, ((c i * h i) / 4 +
            ((∑ j, c i * (h j * X i j)) +
             (∑ j, c i * (w j * H i j))) / 2) := by
          apply Finset.sum_congr rfl
          intro i _
          calc
            _ = (c i * h i) / 4 +
                (c i * ∑ j, (h j * X i j + w j * H i j)) / 2 := by
              unfold dfresh
              ring
            _ = _ := by
              rw [Finset.mul_sum]
              simp only [mul_add, Finset.sum_add_distrib]
        _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_div]
    _ = _ := by rw [hc, hh]; ring

private theorem old_pairing (w h : I → ℝ) (X H L : Mat I) :
    (∑ i, ∑ j, L i j *
        (dscale h i j * X i j + scale w i j * H i j)) =
      (∑ i, ∑ j, scale w i j * L i j * H i j) -
      (∑ i, h i * ∑ j,
        (off (fun a b => L a b * X a b) i j +
         off (fun a b => L a b * X a b) j i)) / 2 := by
  have hd : (∑ i, ∑ j, L i j * (dscale h i j * X i j)) =
      -(∑ i, ∑ j, off (fun a b => L a b * X a b) i j * (h i + h j)) / 2 := by
    calc
      _ = ∑ i, ∑ j,
          -(off (fun a b => L a b * X a b) i j * (h i + h j)) / 2 := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : i = j
        · simp [dscale, off, hij]
        · simp only [dscale, off, if_neg hij]
          ring
      _ = _ := by simp only [← Finset.sum_div, Finset.sum_neg_distrib]
  have hh : (∑ i, ∑ j, L i j * (scale w i j * H i j)) =
      ∑ i, ∑ j, scale w i j * L i j * H i j := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    _ = (∑ i, ∑ j, L i j * (dscale h i j * X i j)) +
        (∑ i, ∑ j, L i j * (scale w i j * H i j)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    _ = _ := by rw [hd, hh, collect_pairs]; ring

private theorem pullState_pairing (w : I → ℝ) (Z : Mat (Option I)) (H : Mat I) :
    mdot (pullState w Z) H =
      (∑ i, ∑ j, scale w i j * Z (some i) (some j) * H i j) +
      (∑ i, ∑ j, freshAdj Z i * w j * H i j) / 2 := by
  unfold mdot pullState
  calc
    _ = ∑ i, ∑ j,
        (scale w i j * Z (some i) (some j) * H i j +
         (freshAdj Z i * w j * H i j) / 2) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.sum_div]

private theorem pullWeight_pairing (X : Mat I) (Z : Mat (Option I)) (h : I → ℝ) :
    vdot (pullWeight X Z) h =
      (∑ i, freshAdj Z i * h i) / 4 +
      (∑ j, h j * ∑ i, freshAdj Z i * X i j) / 2 -
      (∑ i, h i * ∑ j,
        (off (fun a b => Z (some a) (some b) * X a b) i j +
         off (fun a b => Z (some a) (some b) * X a b) j i)) / 2 := by
  unfold vdot pullWeight
  calc
    _ = ∑ i,
        ((freshAdj Z i * h i) / 4 +
         (h i * ∑ j, freshAdj Z j * X j i) / 2 -
         (h i * ∑ j,
           (off (fun a b => Z (some a) (some b) * X a b) i j +
            off (fun a b => Z (some a) (some b) * X a b) j i)) / 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]

theorem stage_adjoint_identity (w h : I → ℝ) (X H : Mat I)
    (Z : Mat (Option I)) :
    mdot Z (dstage w X h H) =
      mdot (pullState w Z) H + vdot (pullWeight X Z) h := by
  have hs : mdot Z (dstage w X h H) =
      (∑ i, ∑ j, Z (some i) (some j) *
        (dscale h i j * X i j + scale w i j * H i j)) +
      ∑ i, freshAdj Z i * dfresh w X h H i := by
    simp only [mdot, Fintype.sum_option, dstage, freshAdj, mul_zero,
      zero_add, add_zero, Finset.sum_add_distrib, add_mul]
    ring
  rw [hs, old_pairing, fresh_pairing, pullState_pairing, pullWeight_pairing]
  ring

end ReversibleGradME
