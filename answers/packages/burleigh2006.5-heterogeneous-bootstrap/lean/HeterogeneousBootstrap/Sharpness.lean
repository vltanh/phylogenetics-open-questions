import HeterogeneousBootstrap.Sensitivity

noncomputable section
attribute [local instance] Classical.dec
open scoped BigOperators

namespace HeterogeneousBootstrap

theorem bernoulli_isLaw (d : ℝ) (h0 : 0 ≤ d) (h1 : d ≤ 1) :
    IsLaw (bernoulli d) := by
  constructor
  · intro b
    cases b <;> simp only [bernoulli, Bool.false_eq_true, ↓reduceIte]
    · linarith
    · exact h0
  · simp only [Fintype.sum_bool, bernoulli, Bool.false_eq_true, ↓reduceIte]
    ring

theorem bernoulli_tv (d : ℝ) (h0 : 0 ≤ d) (h1 : d ≤ 1) :
    tv (bernoulli 0) (bernoulli d) = d := by
  have hz : 0 ≤ 1 - d := by linarith
  have ho : 1 - d ≤ 1 := by linarith
  simp only [tv, overlap, Fintype.sum_bool, bernoulli, Bool.false_eq_true, ↓reduceIte, sub_zero,
    min_eq_left h0, min_eq_right ho]
  ring

theorem offZero_bounded {ι : Type*} : BoundedTest (@offZero ι) := by
  classical
  intro x
  unfold offZero
  split_ifs <;> norm_num

theorem offZero_expectation {ι : Type*} [Fintype ι]
    (p : (ι → Bool) → ℝ) (hp : IsLaw p) :
    expectation p offZero = 1 - p (fun _ => false) := by
  classical
  have heq (x : ι → Bool) : p x * offZero x =
      p x - (if x = (fun _ => false) then p x else 0) := by
    unfold offZero
    split_ifs <;> ring
  unfold expectation
  simp_rw [heq]
  rw [Finset.sum_sub_distrib, hp.2]
  simp

/-- Every prescribed collection of profile errors attains the product bound. -/
theorem product_bound_sharp {ι : Type*} [Fintype ι]
    (d : ι → ℝ) (h0 : ∀ i, 0 ≤ d i) (h1 : ∀ i, d i ≤ 1) :
    (∀ i, IsLaw (bernoulli 0) ∧ IsLaw (bernoulli (d i)) ∧
      tv (bernoulli 0) (bernoulli (d i)) = d i) ∧
    expectation (tensor (fun _ : ι => bernoulli 0)) offZero = 0 ∧
    expectation (tensor (fun i => bernoulli (d i))) offZero = radius d := by
  have hp : ∀ _ : ι, IsLaw (bernoulli 0) := fun _ => bernoulli_isLaw 0 (by norm_num) (by norm_num)
  have hq : ∀ i, IsLaw (bernoulli (d i)) := fun i => bernoulli_isLaw (d i) (h0 i) (h1 i)
  refine ⟨fun i => ⟨hp i, hq i, bernoulli_tv (d i) (h0 i) (h1 i)⟩, ?_, ?_⟩
  · rw [offZero_expectation _ (tensor_isLaw _ hp)]
    simp [tensor, bernoulli]
  · rw [offZero_expectation _ (tensor_isLaw _ hq)]
    rfl

end HeterogeneousBootstrap
