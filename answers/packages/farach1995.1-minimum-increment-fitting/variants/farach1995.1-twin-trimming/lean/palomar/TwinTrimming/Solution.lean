import TwinTrimming.Main

namespace TwinTrimmingChallenge

open TwinTrimming

theorem target_metric {α : Type} [DecidableEq α] (D : α → α → ℝ) (M e : ℝ)
    (hs : ∀ i j, D i j = D j i) (hb : ∀ i j, 0 ≤ D i j ∧ D i j ≤ M)
    (he : 0 ≤ e) (hm : e ≤ M) (hM : 0 < M) :
    (∀ a, target D M e a a = 0) ∧
    (∀ a b, target D M e a b = target D M e b a) ∧
    (∀ a b, a ≠ b → 0 < target D M e a b) ∧
    (∀ a b c, target D M e a c ≤ target D M e a b + target D M e b c) := by
  exact TwinTrimming.target_metric D M e hs hb he hm hM

theorem forward {α : Type} [DecidableEq α] (D : α → α → ℝ) (M e : ℝ)
    (hM : 0 ≤ M) (he : 0 ≤ e) :
    TwoSidedFit D e → IncrementFit (target D M e) (2 * e) := by
  exact TwinTrimming.forward D M e hM he

theorem reverse {α : Type} [DecidableEq α] (D : α → α → ℝ) (M e t : ℝ)
    (hM : 0 ≤ M)
    (realize : ∀ q : (α × Bool) → (α × Bool) → ℝ, TreeMatrix q → Realization q) :
    IncrementFit (target D M e) t → TwoSidedFit D (max e (t - e)) := by
  exact TwinTrimming.reverse D M e t hM realize

theorem equivalence {α : Type} [DecidableEq α] (D : α → α → ℝ) (M e : ℝ)
    (hM : 0 ≤ M) (he : 0 ≤ e)
    (realize : ∀ q : (α × Bool) → (α × Bool) → ℝ, TreeMatrix q → Realization q) :
    TwoSidedFit D e ↔ IncrementFit (target D M e) (2 * e) := by
  exact TwinTrimming.equivalence D M e hM he realize

theorem gap_transfer {α : Type} [DecidableEq α] (D : α → α → ℝ) (M e G t : ℝ)
    (hM : 0 ≤ M) (heg : e < G) (ht : t < e + G)
    (realize : ∀ q : (α × Bool) → (α × Bool) → ℝ, TreeMatrix q → Realization q)
    (hno : ∀ δ : ℝ, δ < G → ¬ TwoSidedFit D δ) :
    ¬ IncrementFit (target D M e) t := by
  exact TwinTrimming.gap_transfer D M e G t hM heg ht realize hno

end TwinTrimmingChallenge
