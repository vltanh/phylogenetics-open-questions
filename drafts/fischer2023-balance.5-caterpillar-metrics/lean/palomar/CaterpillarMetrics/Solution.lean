module
public import CaterpillarMetrics.Main
public noncomputable section
namespace CaterpillarMetricsChallenge
open CaterpillarMetrics Filter Topology
open scoped BigOperators

theorem rootRankIdentity (t : Tree) (ht : binary t) : Nat.dist (rank t) (rank (cat (leaves t)))=rank (cat (leaves t))-rank t := by
  apply CaterpillarMetrics.rootRankIdentity <;> assumption

theorem absoluteHistogram (t : Tree) (ht : binary t) : lOne t=2*(leaves t-fringeMax t) := by
  apply CaterpillarMetrics.absoluteHistogram <;> assumption

theorem tiedEight : ∃ t, binary t ∧ leaves t=8 ∧ code t≠code (perfect 3) ∧ lOne t=lOne (perfect 3) ∧ ∀ u, binary u → leaves u=8 → lOne u≤lOne t := by
  apply CaterpillarMetrics.tiedEight <;> assumption

theorem multiplicityBound (t : Tree) (ht : binary t) : 3*sq t+1≤(leaves t)^2 := by
  apply CaterpillarMetrics.multiplicityBound <;> assumption

theorem euclideanBound (t : Tree) (ht : binary t) (hn : 2≤leaves t) : 3*lTwoSq t+4≤(leaves t)^2 ∧ (3*lTwoSq t+4=(leaves t)^2 ↔ ∃ h, code t=code (perfect h)) := by
  apply CaterpillarMetrics.euclideanBound <;> assumption

theorem rootedRF (t : Tree) (ht : valid t) (hn : 2≤leaves t) : rf t+2*height t=inside t+leaves t-1 := by
  apply CaterpillarMetrics.rootedRF <;> assumption

theorem binaryRF (h : ℕ) (t : Tree) (ht : binary t) (hs : leaves t=2^h) : rf t≤rf (perfect h) ∧ (rf t=rf (perfect h) ↔ code t=code (perfect h)) := by
  apply CaterpillarMetrics.binaryRF <;> assumption

theorem rfMaximum (n : ℕ) (hn : 2≤n) : (∃ t, valid t ∧ leaves t=n ∧ rf t=maxRF n) ∧ ∀ t, valid t → leaves t=n → rf t≤maxRF n := by
  apply CaterpillarMetrics.rfMaximum <;> assumption

theorem rootSuppression : code (perfect 2)≠code (cat 4) ∧ ∃ xs ∈ orders 4, sides (proper (perfect 2)) 4=sides (catClusters xs) 4 := by
  apply CaterpillarMetrics.rootSuppression <;> assumption

theorem tripletFormula (t : Tree) (h : valid t) : triplets t=localTriplets t ∧ (triplets t=0 ↔ code t=code (cat (leaves t))) := by
  apply CaterpillarMetrics.tripletFormula <;> assumption

theorem tripletMaximum (t : Tree) (h : valid t) : triplets t≤(leaves t).choose 3 ∧ (triplets t=(leaves t).choose 3 ↔ code t=code (star (leaves t))) := by
  apply CaterpillarMetrics.tripletMaximum <;> assumption

theorem binaryTriplets (t : Tree) (ht : binary t) : 2*triplets t≤(leaves t).choose 3 ∧ (2*triplets t=(leaves t).choose 3 ↔ ∃ h, code t=code (perfect h)) := by
  apply CaterpillarMetrics.binaryTriplets <;> assumption
end CaterpillarMetricsChallenge
