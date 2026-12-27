module

public import TaxonSplits.Remainder

@[expose] public noncomputable section

open Finset TaxonSplits
open scoped Classical

namespace TaxonSplitsProof

variable {n : ℕ} {i j k l : Fin n} {s t : Split n}

lemma other_count (h : i ≠ j) : (other i j).card = n - 2 := by
  rw [other,card_erase_of_mem (by simp [Ne.symm h]),card_erase_of_mem (mem_univ _)]
  simp
  omega

lemma pairs_tree (T : Display n) (h : i ≠ j) :
    TreeF T i j = pairs (other i j) (quartetTree T i j) := by
  have hu : other i j = univ.filter (fun k => i ≠ k ∧ j ≠ k) := by ext; simp [mem_other]
  simp only [TreeF,h,↓reduceIte,pairs,hu,sum_filter]
  apply sum_congr rfl
  intro k _
  split
  · apply sum_congr rfl
    intro l _
    split_ifs <;> tauto
  simp only [show ∀ l, ¬ (k < l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l) from fun _ => by tauto,
    ↓reduceIte,sum_const_zero]

lemma pairs_linear (T : Display n) (h : i ≠ j) :
    FirstOrder T i j = pairs (other i j) (local_linear T i j) := by
  let a := other i j
  let term (s : Split n) k l := T.deficit s * contribution s i j k l
  have hh : pairs a (local_linear T i j) =
      pairs a (fun _ _ => 1/3) + ∑ s ∈ T.splits, pairs a (term s) := by
    unfold pairs
    rw [sum_comm (s := T.splits),← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rw [sum_comm (s := T.splits),← sum_add_distrib]
    apply sum_congr rfl
    intro l _
    by_cases hkl : k < l <;> simp [hkl,local_linear,term]
  rw [hh,pair_const,FirstOrder]
  congr 1
  · simp [base,h,a,other_count h]
    ring
  apply sum_congr rfl
  intro s _
  rw [← coefficient_count s h]
  simp [pairs,mul_sum,term,a]

/-- `thm:approx` The product remainder is monotone in the set of active edges. -/
theorem tree_product_bound {n : ℕ} (tree : Display n) (hv : ValidDisplay tree) (i j : Fin n) :
    |TreeF tree i j - FirstOrder tree i j| ≤
      ((n-2).choose 2 : ℝ)/3 * (2 * defect tree tree.splits) := by
  have hp := (defect_bounds tree hv _ (Subset.refl _)).2.2.1
  by_cases h : i = j
  · simp [TreeF,FirstOrder,h,base,coefficient]
    positivity
  rw [pairs_tree tree h,pairs_linear tree h]
  let b := 2 * defect tree tree.splits / 3
  have hb : 0 ≤ b := by unfold b; positivity
  have he : pairs (other i j) (fun _ _ => b) =
      ((n-2).choose 2 : ℝ)/3 * (2 * defect tree tree.splits) := by
    rw [pair_const,other_count h]; unfold b; ring
  rw [← he]
  unfold pairs
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k hk
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro l hl
  by_cases he' : k < l
  · simpa only [he',↓reduceIte] using
      (quartet_error tree hv h hk hl he'.ne : _ ≤ b)
  simp [he']

/-- `thm:approx` A quadratic bound uniform over taxon pairs. -/
theorem tree_expansion {n : ℕ} (hn : 4 ≤ n) (tree : Display n) (hv : ValidDisplay tree) :
    ∀ i j, |TreeF tree i j - FirstOrder tree i j| ≤
      ((n-2).choose 2 : ℝ)/3 * (τ tree)^2 := by
  intro i j
  have hB : 0 < ((n-2).choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (show 2 ≤ n-2 by omega)
  exact (tree_product_bound tree hv i j).trans (mul_le_mul_of_nonneg_left
    (defect_bounds tree hv _ (Subset.refl _)).2.2.2 (by positivity))

/-- `thm:approx` The mixture error is bounded by the weighted product remainders. -/
theorem mixture_product_bound {n z : ℕ} (tree : Fin z → Display n)
    (w : Fin z → ℝ) (hw : ∀ k, 0 ≤ w k) (ht : ∀ k, ValidDisplay (tree k)) :
    ∀ i j, |MixtureF tree w i j - MixtureLinear tree w i j| ≤ productError tree w := by
  intro i j
  unfold MixtureF MixtureLinear productError
  rw [← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k _
  rw [← mul_sub,abs_mul,abs_of_nonneg (hw k),mul_left_comm _ (w k)]
  exact mul_le_mul_of_nonneg_left (tree_product_bound _ (ht k) i j) (hw k)

/-- `thm:approx` The product estimate implies the squared length estimate. -/
theorem product_le_error {n z : ℕ} (tree : Fin z → Display n)
    (w : Fin z → ℝ) (hw : ∀ k, 0 ≤ w k) (ht : ∀ k, ValidDisplay (tree k)) :
    productError tree w ≤ Error tree w := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (defect_bounds _ (ht k) _ (Subset.refl _)).2.2.2 (hw k)

/-- `thm:approx` Average the tree estimate with nonnegative weights. -/
theorem mixture_expansion {n z : ℕ} (hn : 4 ≤ n) (tree : Fin z → Display n)
    (w : Fin z → ℝ) (hw : ∀ k, 0 ≤ w k) (ht : ∀ k, ValidDisplay (tree k)) :
    ∀ i j, |MixtureF tree w i j - MixtureLinear tree w i j| ≤ Error tree w := by
  intro i j
  unfold MixtureF MixtureLinear Error
  rw [← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k _
  rw [← mul_sub,abs_mul,abs_of_nonneg (hw k),mul_left_comm _ (w k)]
  exact mul_le_mul_of_nonneg_left (tree_expansion hn _ (ht k) i j) (hw k)

end TaxonSplitsProof
