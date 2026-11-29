module

public import RootBlob.TreeLaws
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace RootBlob.BinaryTree

open scoped BigOperators

theorem sum_square_nonneg {α : Type*} [Fintype α] (w : α → ℝ) :
    0 ≤ ∑ c, ∑ d, w c * w d := by
  rw [← Fintype.sum_mul_sum]
  exact mul_self_nonneg _

/-- The rooted triple kernel is positive semidefinite in its cherry arguments. -/
theorem triple_psd (T : BinaryTree) (a : Leaves T) (w : Leaves T → ℝ) :
    0 ≤ ∑ c, ∑ d, w c * w d * triple T c d a := by
  induction T with
  | leaf =>
    simp only [Leaves, leavesFintype, Fintype.sum_unique, triple]
    have := mul_self_nonneg (w ())
    linarith
  | node l r il ir =>
    cases a with
    | inl a =>
      have hl := il a (fun x => w (.inl x))
      have hr := sum_square_nonneg (fun y => w (.inr y))
      simp only [Leaves, leavesFintype, Fintype.sum_sum_type, triple, mul_zero, mul_one,
        Finset.sum_const_zero, add_zero, zero_add, Finset.sum_add_distrib]
      exact add_nonneg hl hr
    | inr a =>
      have hl := sum_square_nonneg (fun x => w (.inl x))
      have hr := ir a (fun y => w (.inr y))
      simp only [Leaves, leavesFintype, Fintype.sum_sum_type, triple, mul_zero, mul_one,
        Finset.sum_const_zero, add_zero, zero_add, Finset.sum_add_distrib]
      exact add_nonneg hl hr

/-- The quartet slice minus the outer product of its rooted triple vector is PSD. -/
theorem quartet_residual_psd (T : BinaryTree) (a b : Leaves T) (w : Leaves T → ℝ) :
    0 ≤ ∑ c, ∑ d, w c * w d *
      (quartet T a b c d - triple T a b c * triple T a b d) := by
  induction T with
  | leaf =>
    simp only [Leaves, leavesFintype, Fintype.sum_unique, quartet, triple]
    have := mul_self_nonneg (w ())
    linarith
  | node l r il ir =>
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have hl := il a b (fun x => w (.inl x))
        simpa only [Leaves, leavesFintype, Fintype.sum_sum_type, quartet, triple, mul_one,
          one_mul, sub_self, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
          Finset.sum_add_distrib] using hl
      | inr b =>
        have hl := triple_psd l a (fun x => w (.inl x))
        have hr := triple_psd r b (fun y => w (.inr y))
        simpa only [Leaves, leavesFintype, Fintype.sum_sum_type, quartet, triple, zero_mul,
          mul_zero, sub_zero, Finset.sum_const_zero, add_zero, zero_add,
          Finset.sum_add_distrib] using add_nonneg hl hr
    | inr a =>
      cases b with
      | inl b =>
        have hl := triple_psd l b (fun x => w (.inl x))
        have hr := triple_psd r a (fun y => w (.inr y))
        simpa only [Leaves, leavesFintype, Fintype.sum_sum_type, quartet, triple, zero_mul,
          mul_zero, sub_zero, Finset.sum_const_zero, add_zero, zero_add,
          Finset.sum_add_distrib] using add_nonneg hl hr
      | inr b =>
        have hr := ir a b (fun y => w (.inr y))
        simpa only [Leaves, leavesFintype, Fintype.sum_sum_type, quartet, triple, mul_one,
          one_mul, sub_self, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
          Finset.sum_add_distrib] using hr

/-- A quartet kernel obtained from any finite binary genealogy is PSD. -/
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
