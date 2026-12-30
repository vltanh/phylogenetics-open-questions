module

public import CalibratedGap.ProductDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace CalibratedGap

variable {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type} [∀ i, Fintype (β i)]

omit [Fintype ι] [∀ i, Fintype (β i)] in
lemma joinSelf (i : ι) (x : β i) (y : Rest β i) : join i x y i = x := by
  simp [join, Equiv.piSplitAt_symm_apply]

omit [Fintype ι] [∀ i, Fintype (β i)] in
lemma joinOther (i : ι) (x : β i) (y : Rest β i) (j : ι) (h : j ≠ i) :
    join i x y j = y ⟨j,h⟩ := by
  simp [join, Equiv.piSplitAt_symm_apply, h]

/-- `lem:product` Products of normalized finite rows give a normalized law. -/
theorem jointLaw (p : ∀ i, β i → ℝ) (hp : ∀ i, Law (p i)) : Law (joint p) := by
  refine ⟨fun x => prod_nonneg fun i _ => (hp i).1 (x i),?_⟩
  unfold joint
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun i _ => (hp i).2

lemma splitProduct (p : ∀ i, β i → ℝ) (A : (∀ i, β i) → ℝ) (i : ι) :
    (∑ x, joint p x * A x) =
    ∑ y : Rest β i, (∏ j, p j.val (y j)) * ∑ x, p i x * A (join i x y) := by
  rw [← Equiv.sum_comp (Equiv.piSplitAt i β).symm, Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro y _
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  unfold joint
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
  have e (j : {j // j ≠ i}) : join i x y j.val = y j := joinOther _ _ _ _ j.property
  change p i (join i x y i) * (∏ j : {j // j ≠ i}, p j.val (join i x y j.val)) *
    A (join i x y) = _
  simp only [joinSelf, e]
  ring

/-- `lem:product` A one-coordinate comparison with the others fixed extends to independent products. -/
theorem compareProduct (p q : ∀ i, β i → ℝ) (A : (∀ i, β i) → ℝ)
    (hp : ∀ i x, 0 ≤ p i x) (hq : ∀ i x, 0 ≤ q i x)
    (h : ∀ i (y : Rest β i), (∑ x, p i x * A (join i x y)) ≤ ∑ x, q i x * A (join i x y)) :
    (∑ x, joint p x * A x) ≤ ∑ x, joint q x * A x := by
  let mixed (s : Finset ι) (i : ι) (x : β i) := if i ∈ s then p i x else q i x
  have le (s : Finset ι) : (∑ x, joint (mixed s) x * A x) ≤ ∑ x, joint q x * A x := by
    induction s using Finset.induction_on with
    | empty => simp [mixed]
    | @insert i s hi ih =>
      refine le_trans ?_ ih
      rw [splitProduct _ _ i, splitProduct (mixed s) _ i]
      apply sum_le_sum
      intro y _
      have eq : (∏ j : {j // j ≠ i}, mixed (insert i s) j.val (y j)) =
          ∏ j : {j // j ≠ i}, mixed s j.val (y j) := by
        apply prod_congr rfl
        intro j _
        simp [mixed, j.property]
      rw [eq]
      apply mul_le_mul_of_nonneg_left
      · simpa [mixed, hi] using h i y
      · apply prod_nonneg
        intro j _
        unfold mixed
        split
        · apply hp
        · apply hq
  simpa [mixed] using le univ

end CalibratedGap
