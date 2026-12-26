module
public import UnrootedBalance.Main
public noncomputable section
namespace UnrootedBalanceChallenge
open UnrootedBalance Filter Topology
open scoped BigOperators

theorem weightedPath {N n : ℕ} (t : Tree N n) (hn : 3 ≤ n) (ht : Valid t)
    (w : ℕ → ℝ) (hw : ∀ j, 2 ≤ j → j ≤ n/2 → 0 ≤ w j) :
    B t w = total w (splits t) + total w (cat (Equiv.refl (Fin n))) - 2*longest t w := by
  apply UnrootedBalance.weightedPath <;> assumption

theorem unitScore {N n : ℕ} (t : Tree N n) (hn : 3 ≤ n) (ht : Valid t) :
    B t (fun _ => 1) = (n : ℝ) + internal t - 2*diameter t := by
  apply UnrootedBalance.unitScore <;> assumption

theorem binaryScore {N n : ℕ} (t : Tree N n) (hn : 3 ≤ n) (ht : Valid t) (hb : Binary t) :
    B t (fun _ => 1) = 2*((n : ℝ)-1-diameter t) := by
  apply UnrootedBalance.binaryScore <;> assumption

theorem zeroCaterpillar {N n : ℕ} (t : Tree N n) (hn : 3 ≤ n) (ht : Valid t)
    (w : ℕ → ℝ) (hw : ∀ j, 2 ≤ j → j ≤ n/2 → 0 < w j) :
    B t w = 0 ↔ ∃ p, splits t = cat p := by
  apply UnrootedBalance.zeroCaterpillar <;> assumption

theorem separatesEleven :
    ∃ t u : Tree 20 11, Valid t ∧ Valid u ∧ Binary t ∧ Binary u ∧
    spectrum t = spectrum u ∧ diameter t = 8 ∧ diameter u = 7 ∧
    B t (fun _ => 1) = 4 ∧ B u (fun _ => 1) = 6 := by
  apply UnrootedBalance.separatesEleven <;> assumption

theorem capacity {N n : ℕ} (t : Tree N n) (hn : 3 ≤ n) (ht : Valid t) :
    n ≤ (q (diameter t) + excess t)*c (diameter t) := by
  apply UnrootedBalance.capacity <;> assumption

theorem sharpBinary {n : ℕ} (hn : 3 ≤ n) :
    (∀ N (t : Tree N n), Valid t → Binary t → dZero n ≤ diameter t) ∧
    ∃ N (t : Tree N n), Valid t ∧ Binary t ∧ diameter t = dZero n := by
  apply UnrootedBalance.sharpBinary <;> assumption

theorem sharpArbitrary {n : ℕ} (hn : 3 ≤ n) :
    (∀ N (t : Tree N n), Valid t → B t (fun _ => 1) ≤ 2*(n : ℝ)-2-minCost n) ∧
    ∃ N (t : Tree N n), Valid t ∧ B t (fun _ => 1) = 2*(n : ℝ)-2-minCost n := by
  apply UnrootedBalance.sharpArbitrary <;> assumption

theorem equalityArbitrary {N n : ℕ} (t : Tree N n) (hn : 3 ≤ n) (ht : Valid t) :
    B t (fun _ => 1) = 2*(n : ℝ)-2-minCost n ↔
    diameter t ≤ dZero n ∧ cost n (diameter t) = minCost n ∧ excess t = pMin n (diameter t) := by
  apply UnrootedBalance.equalityArbitrary <;> assumption

theorem countDiameter (n d : ℕ) (hn : 3 ≤ n) (hd : 2 ≤ d) (labeled : Bool) :
    (count n d labeled : ℚ) = (if labeled then (n.factorial : ℚ) else 1) * (U labeled d).coeff n := by
  apply UnrootedBalance.countDiameter <;> assumption
end UnrootedBalanceChallenge
