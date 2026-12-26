module
public import JointNeutrality.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace JointNeutrality
open Finset
open scoped Classical

variable {X Y I : Type} [Fintype X] [Fintype I]

private lemma slack_sum (p q f g : X → ℝ) (k : ℝ) :
    (∑ x, (q x - k * p x) * (f x - g x)) =
      mean q f - mean q g - (k * mean p f - k * mean p g) := by
  unfold mean
  simp only [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype X] in
private lemma slack_nonneg (p q f g : X → ℝ) (k : ℝ) (_hf : rule f) (hg : rule g)
    (high : ∀ x, k * p x < q x → f x = 1)
    (low : ∀ x, q x < k * p x → f x = 0) (x : X) :
    0 ≤ (q x - k * p x) * (f x - g x) := by
  rcases lt_trichotomy (k * p x) (q x) with h | h | h
  · rw [high x h]
    exact mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr (hg x).2)
  · rw [h, sub_self, zero_mul]
  · rw [low x h]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le) (sub_nonpos.mpr (hg x).1)

theorem optimal (p q f g : X → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hf : rule f) (hg : rule g) (size : mean p g ≤ mean p f)
    (high : ∀ x, k * p x < q x → f x = 1)
    (low : ∀ x, q x < k * p x → f x = 0) :
    mean q g ≤ mean q f := by
  have hs := slack_sum p q f g k
  have h : 0 ≤ ∑ x, (q x - k * p x) * (f x - g x) :=
    sum_nonneg fun x _ => slack_nonneg p q f g k hf hg high low x
  linarith only [hs, h, mul_le_mul_of_nonneg_left size hk]

theorem equality (p q f g : X → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hf : rule f) (hg : rule g) (size : mean p g ≤ mean p f)
    (high : ∀ x, k * p x < q x → f x = 1)
    (low : ∀ x, q x < k * p x → f x = 0) :
    mean q g = mean q f ↔
      k * mean p g = k * mean p f ∧ ∀ x, q x ≠ k * p x → g x = f x := by
  have hs := slack_sum p q f g k
  have h (x : X) (_ : x ∈ univ) := slack_nonneg p q f g k hf hg high low x
  constructor
  · intro he
    have hz : (∑ x, (q x - k * p x) * (f x - g x)) = 0 := by
      linarith only [hs, he, sum_nonneg h, mul_le_mul_of_nonneg_left size hk]
    refine ⟨by linarith only [hs, he, hz], ?_⟩
    intro x hx
    have hx0 := (sum_eq_zero_iff_of_nonneg h).mp hz x (mem_univ x)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hx0).resolve_left (sub_ne_zero.mpr hx))).symm
  · rintro ⟨he, heq⟩
    have hz : (∑ x, (q x - k * p x) * (f x - g x)) = 0 := by
      refine sum_eq_zero fun x _ => ?_
      rcases eq_or_ne (q x) (k * p x) with hx | hx
      · rw [hx, sub_self, zero_mul]
      · rw [heq x hx, sub_self, mul_zero]
    linarith only [hs, he, hz]

theorem crossing (p q f : X → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hf : rule f) (stat : X → Y) (b : Y → ℝ) (hg : rule (b ∘ stat))
    (size : mean p (b ∘ stat) ≤ mean p f)
    (high : ∀ x, k * p x < q x → f x = 1)
    (low : ∀ x, q x < k * p x → f x = 0)
    (x y : X) (same : stat x = stat y) (large : k * p x < q x)
    (small : q y < k * p y) :
    mean q (b ∘ stat) < mean q f := by
  refine lt_of_le_of_ne (optimal p q f _ k hk hf hg size high low) ?_
  intro he
  have eq := ((equality p q f _ k hk hf hg size high low).mp he).2
  have hx := eq x large.ne'
  have hy := eq y small.ne
  rw [Function.comp_apply, same, high x large] at hx
  rw [Function.comp_apply, low y small] at hy
  exact one_ne_zero (hx.symm.trans hy)

end JointNeutrality
