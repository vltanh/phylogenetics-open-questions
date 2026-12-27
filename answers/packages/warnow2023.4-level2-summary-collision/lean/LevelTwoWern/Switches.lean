module
public import LevelTwoWern.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern

lemma switch_basic {N : Network} (hc : N.contacts = firstNet.contacts) (h : History) :
    Switch N h = Switch N (basicHistory (h (10,11), h (14,15))) := by
  funext a b
  simp [Switch, hc, firstNet, Receives, IsContactArc, basicHistory]

lemma descends_basic {N : Network} (hc : N.contacts = firstNet.contacts) (h : History)
    (x : ℕ) (C : Finset ℕ) :
    Descends N h x C ↔ Descends N (basicHistory (h (10,11), h (14,15))) x C := by
  unfold Descends
  rw [switch_basic hc h]

lemma same_displays {N M : Network} (hl : N.leaves = M.leaves) (hc : Clades N = Clades M) :
    ∀ a b c d, Displays N a b c d ↔ Displays M a b c d := by
  intro a b c d
  unfold Displays SplitSides
  rw [hl,hc]

end LevelTwoWern
