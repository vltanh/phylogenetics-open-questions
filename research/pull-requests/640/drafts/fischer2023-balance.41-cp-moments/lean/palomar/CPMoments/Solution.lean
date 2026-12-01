module
public import CPMoments.Main
public noncomputable section
namespace CPMomentsChallenge
open CPMoments Filter Topology
open scoped BigOperators

theorem openGap (M : Model) (D i j lo hi k : ℕ) (hi0 : 1≤i) (hj0 : 1≤j) (hsmall : min i j≤D) (hgap : ∀ a ∈ cuts D, ¬(lo<a ∧ a<hi)) : joint M i j (fun a b => lo<max a b ∧ max a b<hi) k = star (on M i (fun r => lo<r ∧ r<hi) h) (on M j (·≤lo) id) k + star (on M j (fun r => lo<r ∧ r<hi) h) (on M i (·≤lo) id) k := by
  apply CPMoments.openGap <;> assumption

theorem pointBoundary (M : Model) (i j x b k : ℕ) (hb : b≤x) : joint M i j (fun a c => max a c=x ∧ min a c≤b) k = boundary M i j x b k := by
  apply CPMoments.pointBoundary <;> assumption

theorem parentCut (M : Model) (n x b k : ℕ) (hn : 2≤n) (hx : 1≤b ∧ b≤x) : on M n (·≤h x+b) id k = ∑ i ∈ Finset.Ico 1 n, (branchWeight M n i : ℝ)*(joint M i (n-i) (fun a c => max a c<x) k + boundary M i (n-i) x b k) := by
  apply CPMoments.parentCut <;> assumption

theorem finiteMoments (M : Model) (n : ℕ) (hn : 1≤n) : raw M n 1=on M n (fun _ => True) id 1 / total M n ∧ variance M n = on M n (fun _ => True) id 2 / total M n-(on M n (fun _ => True) id 1 / total M n)^2 := by
  apply CPMoments.finiteMoments <;> assumption

theorem threeLargest (n : ℕ) (hn : 5≤n) : thirdRank n < pseudoRank n ∧ pseudoRank n < catRank n ∧ thirdRank n ∈ support n ∧ pseudoRank n ∈ support n ∧ catRank n ∈ support n ∧ ∀ r ∈ support n, r≤thirdRank n ∨ r=pseudoRank n ∨ r=catRank n := by
  apply CPMoments.threeLargest <;> assumption

theorem secondProbability (n : ℕ) (hn : 5≤n) : ppseudo .yule n=pcat .yule n/2 ∧ ppseudo .uniform n=pcat .uniform n/4 := by
  apply CPMoments.secondProbability <;> assumption

theorem finiteRemainder (M : Model) (n j : ℕ) (hn : 5≤n) (hj : 1≤j) : 0≤remainder M n j ∧ remainder M n j≤(thirdRank n : ℝ)^j := by
  apply CPMoments.finiteRemainder <;> assumption

theorem momentCorrection (M : Model) (j : ℕ) (hj : 1≤j) : Tendsto (fun n => remainder M n j / (ppseudo M n*(pseudoRank n : ℝ)^j)) atTop (𝓝 0) := by
  apply CPMoments.momentCorrection <;> assumption

theorem varianceCorrection (M : Model) : Tendsto (fun n => (variance M n-pcat M n*(1-pcat M n)*(catRank n : ℝ)^2)/(-2*pcat M n*ppseudo M n*catRank n*pseudoRank n)) atTop (𝓝 1) := by
  apply CPMoments.varianceCorrection <;> assumption
end CPMomentsChallenge
