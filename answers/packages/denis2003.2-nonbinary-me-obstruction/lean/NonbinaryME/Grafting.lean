import NonbinaryME.Threshold

namespace NonbinaryME

open scoped BigOperators

theorem weighted_group_sum {X : Type*} [Fintype X]
    (g : X → Leaf) (w : X → ℝ) (f : Leaf → ℝ) :
    (∑ x, w x * f (g x)) = ∑ i, groupMass g w i * f i := by
  classical
  calc
    _ = ∑ x, ∑ i, (if g x = i then w x else 0) * f i := by
      apply Finset.sum_congr rfl
      intro x hx
      simp only [ite_mul, zero_mul]
      simp
    _ = ∑ i, ∑ x, (if g x = i then w x else 0) * f i := Finset.sum_comm
    _ = ∑ i, groupMass g w i * f i := by
      simp only [groupMass, Finset.sum_mul]

theorem familyResidual_symm (r : ℝ) (i j : Leaf) :
    familyResidual r i j = familyResidual r j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem familyResidual_diag (r : ℝ) (i : Leaf) : familyResidual r i i = 0 := by
  fin_cases i <;> rfl

theorem familyResidual_balance (r : ℝ) (i : Leaf) :
    (∑ j, familyWeights r j * familyResidual r i j) = 0 := by
  fin_cases i <;> simp [familyWeights, familyResidual, Fin.sum_univ_succ] <;> ring

theorem lifted_balance {X : Type*} [Fintype X]
    (g : X → Leaf) (w : X → ℝ) (r : ℝ)
    (hm : ∀ i, groupMass g w i = familyWeights r i) (x : X) :
    (∑ y, w y * familyResidual r (g x) (g y)) = 0 := by
  rw [weighted_group_sum g w (familyResidual r (g x))]
  simp only [hm]
  exact familyResidual_balance r (g x)

theorem supported_cut_orthogonal {X : Type*} [Fintype X] [DecidableEq X]
    (g : X → Leaf) (w : X → ℝ) (r : ℝ)
    (hm : ∀ i, groupMass g w i = familyWeights r i)
    (S : Finset X) (hs : ∃ i, ∀ x ∈ S, g x = i) :
    (∑ x, ∑ y, w x * w y * familyResidual r (g x) (g y) * cutCoeff S (x, y)) = 0 := by
  classical
  let z (x : X) : ℝ := if x ∈ S then 1 else 0
  have hp (x y : X) :
      familyResidual r (g x) (g y) * cutCoeff S (x, y) =
        familyResidual r (g x) (g y) * (z x + z y) := by
    obtain ⟨i, hi⟩ := hs
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ S
      · rw [hi x hx, hi y hy, familyResidual_diag]
        simp
      · simp [cutCoeff, z, hx, hy]
    · by_cases hy : y ∈ S
      · simp [cutCoeff, z, hx, hy]
      · simp [cutCoeff, z, hx, hy]
  calc
    _ = ∑ x, ∑ y,
        ((z x * w x) * (w y * familyResidual r (g x) (g y)) +
          (z y * w y) * (w x * familyResidual r (g y) (g x))) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      calc
        _ = w x * w y * (familyResidual r (g x) (g y) * cutCoeff S (x, y)) := by ring
        _ = w x * w y * (familyResidual r (g x) (g y) * (z x + z y)) := by rw [hp x y]
        _ = _ := by rw [familyResidual_symm r (g y) (g x)]; ring
    _ = (∑ x, ∑ y, (z x * w x) *
        (w y * familyResidual r (g x) (g y))) +
        (∑ y, ∑ x, (z y * w y) *
        (w x * familyResidual r (g y) (g x))) := by
      simp only [Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    _ = (∑ x, (z x * w x) *
        (∑ y, w y * familyResidual r (g x) (g y))) +
        (∑ y, (z y * w y) *
        (∑ x, w x * familyResidual r (g y) (g x))) := by
      simp only [Finset.mul_sum]
    _ = 0 := by simp only [lifted_balance g w r hm, mul_zero, Finset.sum_const_zero, add_zero]

theorem graft_residual {X E : Type*} [Fintype X] [DecidableEq X] [Fintype E]
    (g : X → Leaf) (S : E → Finset X) (base : Sum Leaf E → ℝ)
    (r : ℝ) (hr : 0 < r) (h : ℝ) (p : X × X) :
    graftData g S base h p - predict (decoratedMatrix g S) (graftFit r base h) p =
      h * familyResidual r (g p.1) (g p.2) := by
  have hd : familyDen r ≠ 0 := ne_of_gt (familyDen_pos r hr)
  generalize hi : g p.1 = i
  generalize hj : g p.2 = j
  fin_cases i <;> fin_cases j <;>
    simp [graftData, predict, decoratedMatrix, graftFit, groupSet, cutCoeff,
      macroCut, macroSide, familyShift, familyResidual, hi, hj,
      Fintype.sum_sum_type, Fin.sum_univ_succ]
  all_goals
    field_simp [hd] <;> simp [familyDen] <;> ring

/-- Theorem 6: four-block decoration preserves a certified global LS minimizer. -/
theorem graft_minimizes {X E : Type*} [Fintype X] [DecidableEq X] [Fintype E]
    (g : X → Leaf) (w : X → ℝ) (S : E → Finset X)
    (base : Sum Leaf E → ℝ) (r : ℝ) (hr : 0 < r) (h : ℝ)
    (hw : ∀ x, 0 < w x)
    (hm : ∀ i, groupMass g w i = familyWeights r i)
    (hs : ∀ e, ∃ i, ∀ x ∈ S e, g x = i) :
    Minimizes (fun p : X × X => w p.1 * w p.2)
      (graftData g S base h) (decoratedMatrix g S) (graftFit r base h) := by
  apply normal_minimizes
  · intro p
    exact (mul_pos (hw p.1) (hw p.2)).le
  · intro e
    cases e with
    | inl i =>
      have hc := supported_cut_orthogonal g w r hm (groupSet g i)
        ⟨i, fun x hx => (Finset.mem_filter.mp hx).2⟩
      simp only [Fintype.sum_prod_type]
      simp_rw [graft_residual g S base r hr h]
      change (∑ x, ∑ y, w x * w y *
        (h * familyResidual r (g x) (g y)) * cutCoeff (groupSet g i) (x, y)) = 0
      calc
        _ = h * (∑ x, ∑ y, w x * w y * familyResidual r (g x) (g y) *
            cutCoeff (groupSet g i) (x, y)) := by
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x hx
          apply Finset.sum_congr rfl
          intro y hy
          ring
        _ = 0 := by rw [hc]; ring
    | inr e =>
      have hc := supported_cut_orthogonal g w r hm (S e) (hs e)
      simp only [Fintype.sum_prod_type]
      simp_rw [graft_residual g S base r hr h]
      change (∑ x, ∑ y, w x * w y *
        (h * familyResidual r (g x) (g y)) * cutCoeff (S e) (x, y)) = 0
      calc
        _ = h * (∑ x, ∑ y, w x * w y * familyResidual r (g x) (g y) *
            cutCoeff (S e) (x, y)) := by
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x hx
          apply Finset.sum_congr rfl
          intro y hy
          ring
        _ = 0 := by rw [hc]; ring

theorem graft_total {E : Type*} [Fintype E] (base : Sum Leaf E → ℝ)
    (r h : ℝ) :
    total (graftFit r base h) = total base + 8 * r * h / familyDen r := by
  simp [total, graftFit, familyShift, Fintype.sum_sum_type, Fin.sum_univ_succ]
  ring

theorem graft_undercuts {E : Type*} [Fintype E] (base : Sum Leaf E → ℝ)
    (r : ℝ) (hr : 0 < r) (h : ℝ) (hh : 0 < h)
    (hb : 0 < r ^ 2 - 4 * r + 1) :
    total (graftFit r base h) < total base + h := by
  rw [graft_total]
  have hd := familyDen_pos r hr
  have hm : 8 * r * h < h * familyDen r := by
    unfold familyDen
    nlinarith [mul_pos hh hb]
  have he := (div_lt_iff₀ hd).mpr hm
  linarith

theorem graft_positive {E : Type*} (base : Sum Leaf E → ℝ)
    (r : ℝ) (hr : 4 ≤ r) (h : ℝ) (hh : 0 < h)
    (hb : ∀ i, h ≤ base (.inl i)) (he : ∀ e, 0 < base (.inr e)) :
    ∀ e, 0 < graftFit r base h e := by
  intro e
  cases e with
  | inl i => exact family_positive r hr (fun j => base (.inl j)) h hh hb i
  | inr e => exact he e

end NonbinaryME
