module

public import RootBlob.TreeLaws
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace RootBlob.BinaryTree

open scoped BigOperators

/-- Sum over the single-leaf genealogy, with its concrete finite instance. -/
theorem sum_leaf (f : Leaves .leaf → ℝ) : (∑ x, f x) = f () := by
  change (∑ x : Unit, f x) = f ()
  exact Fintype.sum_unique (fun x : Unit => f x)

/-- Split a leaf sum at the root, preserving the subtree finite instances. -/
theorem sum_node (l r : BinaryTree) (f : Leaves (.node l r) → ℝ) :
    (∑ x, f x) = (∑ x : Leaves l, f (.inl x)) + (∑ y : Leaves r, f (.inr y)) := by
  change (∑ x : Leaves l ⊕ Leaves r, f x) = _
  exact Fintype.sum_sum_type (fun x : Leaves l ⊕ Leaves r => f x)

theorem sum_square_nonneg {α : Type*} [Fintype α] (w : α → ℝ) :
    0 ≤ ∑ c, ∑ d, w c * w d := by
  rw [← Fintype.sum_mul_sum]
  exact mul_self_nonneg _

/-- The rooted triple kernel is positive semidefinite in its cherry arguments. -/
theorem triple_psd (T : BinaryTree) (a : Leaves T) (w : Leaves T → ℝ) :
    0 ≤ ∑ c, ∑ d, w c * w d * triple T c d a := by
  induction T with
  | leaf =>
    simp only [sum_leaf, triple]
    have := mul_self_nonneg (w ())
    linarith
  | node l r il ir =>
    cases a with
    | inl a =>
      have hl := il a (fun x => w (.inl x))
      have hr := sum_square_nonneg (fun y => w (.inr y))
      simp only [sum_node, triple, mul_zero, mul_one,
        Finset.sum_const_zero, add_zero, zero_add, Finset.sum_add_distrib]
      exact add_nonneg hl hr
    | inr a =>
      have hl := sum_square_nonneg (fun x => w (.inl x))
      have hr := ir a (fun y => w (.inr y))
      simp only [sum_node, triple, mul_zero, mul_one,
        Finset.sum_const_zero, add_zero, zero_add, Finset.sum_add_distrib]
      exact add_nonneg hl hr

/-- The quartet slice minus the outer product of its rooted triple vector is PSD. -/
theorem quartet_residual_psd (T : BinaryTree) (a b : Leaves T) (w : Leaves T → ℝ) :
    0 ≤ ∑ c, ∑ d, w c * w d *
      (quartet T a b c d - triple T a b c * triple T a b d) := by
  induction T with
  | leaf =>
    simp only [sum_leaf, quartet, triple]
    have := mul_self_nonneg (w ())
    linarith
  | node l r il ir =>
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have hl := il a b (fun x => w (.inl x))
        simpa only [sum_node, quartet, triple, mul_one,
          one_mul, sub_self, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
          Finset.sum_add_distrib] using hl
      | inr b =>
        have hl := triple_psd l a (fun x => w (.inl x))
        have hr := triple_psd r b (fun y => w (.inr y))
        simpa only [sum_node, quartet, triple, zero_mul,
          mul_zero, sub_zero, Finset.sum_const_zero, add_zero, zero_add,
          Finset.sum_add_distrib] using add_nonneg hl hr
    | inr a =>
      cases b with
      | inl b =>
        have hl := triple_psd l b (fun x => w (.inl x))
        have hr := triple_psd r a (fun y => w (.inr y))
        simpa only [sum_node, quartet, triple, zero_mul,
          mul_zero, sub_zero, Finset.sum_const_zero, add_zero, zero_add,
          Finset.sum_add_distrib] using add_nonneg hl hr
      | inr b =>
        have hr := ir a b (fun y => w (.inr y))
        simpa only [sum_node, quartet, triple, mul_one,
          one_mul, sub_self, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
          Finset.sum_add_distrib] using hr

/-- `thm:psd` The quartet kernel of a binary tree has positive semidefinite slices. -/
theorem quartet_psd (T : BinaryTree) : KernelPSD (quartet T) := by
  intro a b w
  have hs := quartet_residual_psd T a b w
  have hv := sum_square_nonneg (fun c => w c * triple T a b c)
  have hdecomp : (∑ c, ∑ d, w c * w d * quartet T a b c d) =
      (∑ c, ∑ d, w c * w d *
        (quartet T a b c d - triple T a b c * triple T a b d)) +
      (∑ c, ∑ d, (w c * triple T a b c) * (w d * triple T a b d)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hdecomp]
  exact add_nonneg hs hv

end RootBlob.BinaryTree
