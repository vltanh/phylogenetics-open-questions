module
public import Horton.Main
public noncomputable section
namespace HortonChallenge
open Horton Filter Topology
open scoped BigOperators

theorem scoreCounts (w : ℕ → ℝ) (t : Tree) :
    score w t = ∑ i ∈ Finset.range (leaves t), w (i+2)*b (i+2) t := by
  apply Horton.scoreCounts <;> assumption

theorem minAndMax (w : ℕ → ℝ) (hw : ∀ j, 2 ≤ j → 0 ≤ w j) {n : ℕ} (hn : 2 ≤ n) :
    (∀ t, leaves t=n → w 2 ≤ score w t ∧ score w t ≤ cap w n) ∧
    score w (comb n) = w 2 ∧ ∃ t, leaves t=n ∧ score w t=cap w n := by
  apply Horton.minAndMax <;> assumption

theorem characterization (w : ℕ → ℝ) (hw : ∀ j, 2 ≤ j → 0 ≤ w j) :
    Balance (score w) ↔ ∀ h, 2 ≤ h → 0 < w h + w (h+1) := by
  apply Horton.characterization <;> assumption

theorem rootOrder : Balance (fun t => (order t : ℝ)) := by
  apply Horton.rootOrder <;> assumption

theorem cherryRatioFails :
    ¬ Balance (fun t => (leaves t : ℝ)/(b 2 t)) ∧
    ¬ Balance (fun t => -(leaves t : ℝ)/(b 2 t)) := by
  apply Horton.cherryRatioFails <;> assumption

theorem signedMaximum (w : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    (∀ t, leaves t=n → score w t ≤ optimal w true n 1 n) ∧
    ∃ t, leaves t=n ∧ score w t=optimal w true n 1 n := by
  apply Horton.signedMaximum <;> assumption

theorem signedMinimum (w : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    (∀ t, leaves t=n → optimal w false n 1 n ≤ score w t) ∧
    ∃ t, leaves t=n ∧ score w t=optimal w false n 1 n := by
  apply Horton.signedMinimum <;> assumption

theorem momentLayers (m : Model) (w : ℕ → ℝ) (j n k : ℕ) (hj : 2 ≤ j) (hn : 2 ≤ n) :
    moment m w j n k = step m w j n k := by
  apply Horton.momentLayers <;> assumption

theorem orderBound (t : Tree) : 2^(order t-1) ≤ leaves t := by
  apply Horton.orderBound <;> assumption
end HortonChallenge
