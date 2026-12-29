import HeterogeneousBootstrap.Defs

noncomputable section
attribute [local instance] Classical.dec
open scoped BigOperators

namespace HeterogeneousBootstrap

theorem profile_isLaw {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (K : α → β → ℝ)
    (hp : IsLaw p) (hK : ∀ a, IsLaw (K a)) : IsLaw (profile p K) := by
  classical
  constructor
  · intro b
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hp.1 a) ((hK a).1 b)
  · change (∑ b, ∑ a, p a * K a b) = 1
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, fun a => (hK a).2, mul_one]
    exact hp.2

theorem tensor_isLaw {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : (i : ι) → α i → ℝ)
    (hp : ∀ i, IsLaw (p i)) : IsLaw (tensor p) := by
  classical
  constructor
  · intro x
    exact Finset.prod_nonneg fun i _ => (hp i).1 (x i)
  · change (∑ x : (i : ι) → α i, ∏ i, p i (x i)) = 1
    rw [← Fintype.prod_sum]
    simp_rw [fun i => (hp i).2]
    simp

theorem assembled_isLaw {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] {β : Type*} [Fintype β]
    (p : (i : ι) → α i → ℝ)
    (S : ((i : ι) → α i) → β → ℝ)
    (hp : ∀ i, IsLaw (p i)) (hS : ∀ x, IsLaw (S x)) :
    IsLaw (assembled p S) := by
  exact profile_isLaw (tensor p) S (tensor_isLaw p hp) hS

/-- Exact equality for independently resampled loci and separately fitted models. -/
theorem direct_eq_assembled {ι : Type*} [Fintype ι] {α τ : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, Fintype (τ i)] {β : Type*}
    (p : (i : ι) → α i → ℝ)
    (K : (i : ι) → α i → τ i → ℝ)
    (S : ((i : ι) → τ i) → β → ℝ) (b : β) :
    direct p K S b = assembled (fun i => profile (p i) (K i)) S b := by
  classical
  unfold direct assembled tensor profile
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  calc
    (∑ x : (i : ι) → α i,
        (∏ i, p i (x i)) * ((∏ i, K i (x i) (t i)) * S t b)) =
        (∑ x : (i : ι) → α i, ∏ i, p i (x i) * K i (x i) (t i)) * S t b := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.prod_mul_distrib]
      ring
    _ = (∏ i, ∑ a, p i a * K i a (t i)) * S t b := by
      exact congrArg (fun v => v * S t b) (Fintype.prod_sum (fun i a => p i a * K i a (t i))).symm

theorem expectation_bounds {α : Type*} [Fintype α]
    (p h : α → ℝ) (hp : IsLaw p) (hh : BoundedTest h) :
    0 ≤ expectation p h ∧ expectation p h ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun a _ => mul_nonneg (hp.1 a) (hh a).1
  · calc
      expectation p h ≤ ∑ a, p a := by
        apply Finset.sum_le_sum
        intro a _
        exact mul_le_of_le_one_right (hp.1 a) (hh a).2
      _ = 1 := hp.2

end HeterogeneousBootstrap
