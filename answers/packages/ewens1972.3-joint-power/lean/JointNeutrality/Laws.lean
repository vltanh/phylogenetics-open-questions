module
public import JointNeutrality.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace JointNeutrality
open Finset
open scoped Classical

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

theorem mean_mix (w : I → ℝ) (K : I → X → ℝ) (f : X → ℝ) :
    mean (mix w K) f = mean w (pushed K f) := by
  simp only [mean, mix, pushed, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

theorem law_mix (w : I → ℝ) (K : I → X → ℝ) (hw : law w) (hk : ∀ i, law (K i)) :
    law (mix w K) := by
  refine ⟨fun x => sum_nonneg fun i _ => mul_nonneg (hw.1 i) ((hk i).1 x), ?_⟩
  unfold mix
  rw [sum_comm]
  simpa only [← mul_sum, fun i => (hk i).2, mul_one] using
    (show (∑ i, w i * ∑ x, K i x) = 1 by simpa only [fun i => (hk i).2, mul_one] using hw.2)

theorem mix_level (w : I → ℝ) (K : I → X → ℝ) (f : X → ℝ) (α : ℝ)
    (hw : law w) (size : ∀ i, mean (K i) f ≤ α) : mean (mix w K) f ≤ α := by
  rw [mean_mix]
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (size i) (hw.1 i)).trans
    (by rw [← sum_mul, hw.2, one_mul])

theorem collapse (p : X → ℝ) (stat : X → Y) (f : Y → ℝ) :
    mean p (f ∘ stat) = mean (marginal p stat) f := by
  unfold mean marginal
  rw [← sum_fiberwise univ stat (fun x => p x * (f ∘ stat) x)]
  refine sum_congr rfl (fun y _ => ?_)
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by simp [(mem_filter.mp hx).2]

theorem blind (p q : X → ℝ) (stat : X → Y) (eq : marginal p stat = marginal q stat)
    (f : Y → ℝ) : mean q (f ∘ stat) = mean p (f ∘ stat) := by
  rw [collapse, collapse, eq]

theorem law_cond (p : X → ℝ) (D : X → Prop) (nn : ∀ x, 0 ≤ p x)
    (pos : 0 < eventMass p D) : law (conditional p D) := by
  unfold eventMass at pos
  constructor
  · intro x
    unfold conditional
    split
    · exact div_nonneg (nn x) pos.le
    · exact le_rfl
  · unfold conditional
    rw [← sum_filter, ← sum_div, div_self pos.ne']

theorem restrict_mean (p f : X → ℝ) (D : X → Prop) :
    mean (conditional p D) f = (∑ x with D x, p x * f x) / eventMass p D := by
  simp only [mean, conditional, eventMass, sum_filter, sum_div, ite_mul, zero_mul,
    ite_div, zero_div, div_mul_eq_mul_div]

theorem cancel (p : X → ℝ) (D : X → Prop) (c : ℝ) (hc : 0 < c) :
    conditional (fun x => c * p x) D = conditional p D := by
  funext x
  simp only [conditional, ← mul_sum, mul_div_mul_left _ _ hc.ne']

end JointNeutrality
