module
public import JointNeutrality.Laws
public import JointNeutrality.Power
public import JointNeutrality.Cut
public import JointNeutrality.Event
import Mathlib.Tactic
@[expose] public noncomputable section
namespace JointNeutrality
open Finset
open scoped Classical

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

theorem best_score (p q s f : X → ℝ) (c k : ℝ) (hk : 0 ≤ k)
    (hf : threshold s f c)
    (order : ∀ x, (c < s x ∨ k * p x ≥ q x) ∧ (s x < c ∨ q x ≥ k * p x))
    (g : X → ℝ) (hg : rule g) (size : mean p g ≤ mean p f) :
    mean q g ≤ mean q f := by
  apply optimal p q f g k hk hf.1 hg size
  · exact fun x h => hf.2.1 x ((order x).1.resolve_right (not_le.mpr h))
  · exact fun x h => hf.2.2 x ((order x).2.resolve_right (not_le.mpr h))

theorem most_powerful (p q s : X → ℝ) (hp : law p) (nn : ∀ x, 0 ≤ s x)
    (ratio : ∀ x, q x = s x * p x) (α : ℝ) (ha : 0 < α) (hb : α < 1) :
    ∃ c r, threshold s (test s c r) c ∧ mean p (test s c r) = α ∧
      ∀ g, rule g → mean p g ≤ α → mean q g ≤ mean q (test s c r) := by
  obtain ⟨c,r,⟨y,rfl⟩,hf,size⟩ := calibrate p s hp α ha hb
  refine ⟨_,r,hf,size,fun g hg h => best_score p q s _ _ _ (nn y) hf ?_ g hg
    (h.trans size.ge)⟩
  intro x
  rw [ratio x]
  exact ⟨or_iff_not_imp_left.mpr fun h =>
    mul_le_mul_of_nonneg_right (le_of_not_gt h) (hp.1 x),
    or_iff_not_imp_left.mpr fun h =>
    mul_le_mul_of_nonneg_right (le_of_not_gt h) (hp.1 x)⟩

theorem coarse_bound (p q : X → ℝ) (stat : X → Y) (b : Y → ℝ) (hb : rule b)
    (R α : ℝ) (nn : 0 ≤ R) (size : mean p (b ∘ stat) ≤ α)
    (maxRatio : ∀ y, marginal q stat y ≤ R * marginal p stat y) :
    mean q (b ∘ stat) ≤ R * α := by
  rw [collapse] at size ⊢
  refine le_trans ?_ (mul_le_mul_of_nonneg_left size nn)
  unfold mean
  rw [mul_sum]
  exact sum_le_sum fun y _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (maxRatio y) (hb y).1

theorem selected_event (p q : X → ℝ) (D : X → Prop) (α : ℝ) (ha : 0 < α)
    (room : α ≤ eventMass p D) (R : ℝ) (nn : 0 ≤ R)
    (high : ∀ x, D x → q x = R * p x) (upper : ∀ x, q x ≤ R * p x) :
    ∃ f, rule f ∧ mean p f = α ∧ mean q f = R * α ∧
      ∀ g, rule g → mean p g ≤ α → mean q g ≤ mean q f := by
  have pos := ha.trans_le room
  let f := fun x => if D x then α / eventMass p D else (0:ℝ)
  have valid : rule f := by
    intro x
    unfold f
    split
    · exact ⟨div_nonneg ha.le pos.le, (div_le_one pos).mpr room⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have mass : mean p f = α := by
    simp only [mean, f, mul_ite, mul_zero, ← sum_filter, ← sum_mul]
    exact mul_div_cancel₀ α pos.ne'
  have power : mean q f = R * α := by
    refine Eq.trans ?_ (congrArg (R * ·) mass)
    unfold mean
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : D x
    · rw [high x h, mul_assoc]
    · simp [f,h]
  refine ⟨f,valid,mass,power,fun g hg small => ?_⟩
  exact optimal p q f g R nn valid hg (small.trans mass.ge)
    (fun x h => False.elim ((not_lt.mpr (upper x)) h))
    (fun x h => ite_eq_right (show ¬ D x from fun hd => (ne_of_lt h) (high x hd)))

end JointNeutrality
