module

public import GraphPruning.Ceiling
public import GraphPruning.Routing

@[expose] public noncomputable section

namespace GraphPruning.Proof
open Finset

/-- Extremal conditional probabilities when only the leftover mass is unknown. -/
theorem retention (x a d y b : ℝ)
    (hx : 0 ≤ x) (hxa : x ≤ a) (hl : x ≤ y)
    (hr : y-x ≤ b-a) (hu : b-a ≤ d) (hb : 0 < b) :
    x / (a+d) ≤ y / b ∧ y / b ≤ (x+d) / (a+d) ∧
    (x+d) / (a+d) - x / (a+d) = d / (a+d) := by
  have hp : 0 < a+d := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hp hb]
    exact mul_le_mul hl (by linarith) hb.le (hx.trans hl)
  · rw [div_le_div_iff₀ hb hp]
    nlinarith [mul_nonneg (by linarith : 0 ≤ b-a-(y-x)) hp.le,
      mul_nonneg (by linarith : 0 ≤ a-x) (by linarith : 0 ≤ a+d-b)]
  · rw [← sub_div, add_sub_cancel_left]

theorem missing_mass {X : Type*} [Fintype X] (l p : X → ℝ)
    (h : ∀ i, 0 ≤ l i ∧ l i ≤ p i) (ht : ∑ i, p i = 1)
    (s a : Finset X) (hsub : s ⊆ a) (ha : 0 < ∑ i ∈ a, p i) :
    let d := 1 - ∑ i, l i
    let b := ∑ i ∈ a, l i
    let y := (∑ i ∈ s, p i) / ∑ i ∈ a, p i
    let x := ∑ i ∈ s, l i
    x / (b+d) ≤ y ∧ y ≤ (x+d) / (b+d) ∧ (x+d)/(b+d)-x/(b+d) = d/(b+d) := by
  have he (u v : Finset X) (hu : u ⊆ v) :
      ∑ i ∈ u, p i - ∑ i ∈ u, l i ≤ ∑ i ∈ v, p i - ∑ i ∈ v, l i := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_le_sum_of_subset_of_nonneg hu fun i _ _ => sub_nonneg.mpr (h i).2
  apply retention
  · exact sum_nonneg fun i _ => (h i).1
  · exact sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => (h i).1
  · exact sum_le_sum fun i _ => (h i).2
  · exact he s a hsub
  · simpa only [ht] using he a univ (subset_univ a)
  · exact ha

theorem multilocus {I : Type*} [Fintype I] (low trueP high : I → ℝ) (ε : ℝ)
    (h : ∀ i, 0 ≤ low i ∧ low i ≤ trueP i ∧ trueP i ≤ high i ∧
      high i ≤ (1+ε)*low i) :
    (∏ i, low i) ≤ (∏ i, trueP i) ∧ (∏ i, trueP i) ≤ (∏ i, high i) ∧
    (∏ i, high i) ≤ (1+ε)^Fintype.card I * ∏ i, low i := by
  have ht (i) := (h i).1.trans (h i).2.1
  refine ⟨prod_le_prod₀ (fun i _ => (h i).1) (fun i _ => (h i).2.1),
    prod_le_prod₀ (fun i _ => ht i) (fun i _ => (h i).2.2.1), ?_⟩
  have hh := prod_le_prod₀ (s := univ)
    (fun i _ => (ht i).trans (h i).2.2.1) (fun i _ => (h i).2.2.2)
  simpa only [prod_mul_distrib,prod_const,card_univ] using hh

theorem posterior_bounds (x₀ x x₁ y₀ y y₁ : ℝ)
    (hx : 0 ≤ x₀) (hy : 0 ≤ y₀)
    (ha : x₀ ≤ x ∧ x ≤ x₁) (hb : y₀ ≤ y ∧ y ≤ y₁)
    (hp : 0 < x₀ + y₀) :
    x₀/(x₀+y₁) ≤ x/(x+y) ∧ x/(x+y) ≤ x₁/(x₁+y₀) := by
  rw [div_le_div_iff₀ (by linarith : 0 < x₀ + y₁) (by linarith : 0 < x + y),
      div_le_div_iff₀ (by linarith : 0 < x + y) (by linarith : 0 < x₁ + y₀)]
  constructor
  · nlinarith [mul_le_mul ha.1 hb.2 (hy.trans hb.1) (hx.trans ha.1)]
  · nlinarith [mul_le_mul ha.2 hb.1 hy ((hx.trans ha.1).trans ha.2)]

end GraphPruning.Proof
