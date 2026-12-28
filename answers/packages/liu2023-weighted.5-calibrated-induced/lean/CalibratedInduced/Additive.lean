module
public import CalibratedInduced.Dichotomy
public import CalibratedInduced.Splits
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CalibratedInduced
open Finset Filter
open scoped Classical

theorem additive_gap {Mask Edge : Type*} [Fintype Mask] [Fintype Edge]
    (a b : Mask → ℝ) (length : Mask → Edge → ℝ) (cut : Mask → Edge → ColourTree)
    (ha : ∀ s, 0 < a s) (hb : ∀ s, 0 < b s) (hl : ∀ s e, b s ≤ length s e)
    (hr : ∀ s e, (cut s e).hasRed) :
    let gap := fun s => ∑ e, length s e * ((cut s e).splitScore - 1)
    splitDeficit a b (fun s => ∃ e, ¬(cut s e).displayed) ≤ ∑ s, a s * gap s ∧
    ((∑ s, a s * gap s) = 0 ↔ ∀ s e, (cut s e).displayed) := by
  intro gap
  have nonneg (s : Mask) (e : Edge) : 0 ≤ length s e * ((cut s e).splitScore - 1) :=
    mul_nonneg ((hb s).le.trans (hl s e))
      (sub_nonneg.mpr (split_dichotomy _ (hr s e)).1)
  have change (s : Mask) (hs : ∃ e, ¬ (cut s e).displayed) : b s / 2 ≤ gap s := by
    obtain ⟨e,he⟩ := hs
    have h := (split_dichotomy _ (hr s e)).2.2.2 he
    refine le_trans ?_ (single_le_sum (fun x _ => nonneg s x) (mem_univ e))
    nlinarith [hl s e, hb s]
  have same (s : Mask) (hs : ¬ ∃ e, ¬ (cut s e).displayed) : gap s = 0 := by
    push Not at hs
    exact sum_eq_zero fun e _ => by rw [(split_dichotomy _ (hr s e)).2.2.1 (hs e)]; ring
  obtain ⟨h1,h2⟩ := population_gap a b gap (fun s => ∃ e, ¬ (cut s e).displayed)
    ha hb change same
  exact ⟨h1,by simpa using h2⟩

end CalibratedInduced
