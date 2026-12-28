module

public import RootBlob.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace RootBlob

open scoped BigOperators

variable {α : Type*} [Fintype α]

private theorem sum_three_swap (F : α → α → α → ℝ) :
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ a, ∑ b, ∑ c, F a c b := by
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_comm

private theorem sum_three_cycle (F : α → α → α → ℝ) :
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ a, ∑ b, ∑ c, F c a b := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]

private theorem triple_slice (K : α → α → α → α → ℝ)
    (hK : QuartetLaws K) (μ : α → ℝ) (d : α) :
    (∑ a, ∑ b, ∑ c, μ a * μ b * μ c * K a b c d) = (∑ a, μ a) ^ 3 / 3 := by
  let S := ∑ a, ∑ b, ∑ c, μ a * μ b * μ c * K a b c d
  have h₂ : (∑ a, ∑ b, ∑ c, μ a * μ b * μ c * K a c b d) = S := by
    rw [sum_three_swap]
    dsimp [S]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    ring
  have h₃ : (∑ a, ∑ b, ∑ c, μ a * μ b * μ c * K a d b c) = S := by
    calc
      _ = ∑ a, ∑ b, ∑ c, μ a * μ b * μ c * K b c a d := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro c _
        rw [hK.pair_swap a d b c]
      _ = S := by
        rw [sum_three_cycle]
        dsimp [S]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro c _
        ring
  have hsum : S + S + S = (∑ a, μ a) ^ 3 := by
    have hraw : S + (∑ a, ∑ b, ∑ c, μ a * μ b * μ c * K a c b d) +
        (∑ a, ∑ b, ∑ c, μ a * μ b * μ c * K a d b c) = (∑ a, μ a)^3 := by
      dsimp [S]
      simp only [← Finset.sum_add_distrib]
      calc
        _ = ∑ a, ∑ b, ∑ c, μ a * μ b * μ c := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          apply Finset.sum_congr rfl
          intro c _
          calc
            _ = (μ a * μ b * μ c) * (K a b c d + K a c b d + K a d b c) := by ring
            _ = _ := by rw [hK.resolution, mul_one]
        _ = (∑ a, μ a) ^ 3 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          rw [← Finset.sum_mul_sum]
          ring
    rw [h₂, h₃] at hraw
    exact hraw
  change S = _
  linarith

/-- Three identically distributed samples make the three quartet resolutions equiprobable. -/
theorem quartetForm_three_equal (K : α → α → α → α → ℝ)
    (hK : QuartetLaws K) (μ ν : α → ℝ) :
    quartetForm K μ μ μ ν = (∑ a, μ a) ^ 3 * (∑ a, ν a) / 3 := by
  unfold quartetForm
  calc
    _ = ∑ a, ∑ b, ∑ c, ∑ d, ν d * (μ a * μ b * μ c * K a b c d) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ = ∑ d, ν d * (∑ a, ∑ b, ∑ c, μ a * μ b * μ c * K a b c d) := by
      simp_rw [Finset.mul_sum]
      calc
        _ = ∑ a, ∑ d, ∑ b, ∑ c, ν d * (μ a * μ b * μ c * K a b c d) := by
          apply Finset.sum_congr rfl
          intro a _
          calc
            _ = ∑ b, ∑ d, ∑ c, ν d * (μ a * μ b * μ c * K a b c d) := by
              apply Finset.sum_congr rfl
              intro b _
              exact Finset.sum_comm
            _ = _ := Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = (∑ a, μ a) ^ 3 * (∑ a, ν a) / 3 := by
      simp_rw [triple_slice K hK μ, ← Finset.sum_mul]
      ring

/-- Swapping the two distributions in the second pair leaves the average unchanged. -/
theorem quartetForm_swap_last (K : α → α → α → α → ℝ)
    (hK : QuartetLaws K) (f g h k : α → ℝ) :
    quartetForm K f g h k = quartetForm K f g k h := by
  unfold quartetForm
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  rw [hK.pair_right]
  ring

/-- Polarization identity for the difference of the two sampling measures. -/
theorem quartetForm_difference (K : α → α → α → α → ℝ)
    (hK : QuartetLaws K) (μ ν : α → ℝ) :
    quartetForm K μ μ (ν - μ) (ν - μ) =
      quartetForm K μ μ ν ν - 2 * quartetForm K μ μ μ ν + quartetForm K μ μ μ μ := by
  have hcross := quartetForm_swap_last K hK μ μ ν μ
  have hexpand : quartetForm K μ μ (ν - μ) (ν - μ) =
      quartetForm K μ μ ν ν - quartetForm K μ μ μ ν -
      quartetForm K μ μ ν μ + quartetForm K μ μ μ μ := by
    unfold quartetForm
    simp only [Pi.sub_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hexpand, hcross]
  ring

/-- Exact nonnegative energy identity; no stochastic assumptions beyond the two weights. -/
theorem quartet_energy_identity (K : α → α → α → α → ℝ)
    (hK : QuartetLaws K) (μ ν : α → ℝ)
    (hμ : ∑ a, μ a = 1) (hν : ∑ a, ν a = 1) :
    quartetForm K μ μ ν ν - 1 / 3 = quartetForm K μ μ (ν - μ) (ν - μ) := by
  rw [quartetForm_difference K hK μ ν]
  rw [quartetForm_three_equal K hK μ ν, quartetForm_three_equal K hK μ μ, hμ, hν]
  ring

/-- Positive two-leaf kernels have nonnegative energy against a nonnegative first measure. -/
theorem quartet_energy_nonneg (K : α → α → α → α → ℝ)
    (hpsd : KernelPSD K) (μ σ : α → ℝ) (hμ : ∀ a, 0 ≤ μ a) :
    0 ≤ quartetForm K μ μ σ σ := by
  unfold quartetForm
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  have heq : (∑ c, ∑ d, μ a * μ b * σ c * σ d * K a b c d) =
      (μ a * μ b) * ∑ c, ∑ d, σ c * σ d * K a b c d := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [heq]
  exact mul_nonneg (mul_nonneg (hμ a) (hμ b)) (hpsd a b σ)

/-- The paired-sampling inequality on a concrete genealogy kernel. -/
theorem paired_sampling_bound (K : α → α → α → α → ℝ)
    (hK : QuartetLaws K) (hpsd : KernelPSD K) (μ ν : α → ℝ)
    (hμ : IsProbability μ) (hν : IsProbability ν) :
    1 / 3 ≤ quartetForm K μ μ ν ν := by
  have hid := quartet_energy_identity K hK μ ν hμ.2 hν.2
  have hpos := quartet_energy_nonneg K hpsd μ (ν - μ) hμ.1
  linarith

end RootBlob
