module
public import CaterpillarMetrics.Defs
public noncomputable section
namespace CaterpillarMetrics
open scoped BigOperators

theorem rootRankIdentity (t : Tree) (ht : binary t) : Nat.dist (rank t) (rank (cat (leaves t)))=rank (cat (leaves t))-rank t := by
  sorry

theorem absoluteHistogram (t : Tree) (ht : binary t) : lOne t=2*(leaves t-fringeMax t) := by
  sorry

theorem tiedEight : ∃ t, binary t ∧ leaves t=8 ∧ code t≠code (perfect 3) ∧ lOne t=lOne (perfect 3) ∧ ∀ u, binary u → leaves u=8 → lOne u≤lOne t := by
  sorry

theorem multiplicityBound (t : Tree) (ht : binary t) : 3*sq t+1≤(leaves t)^2 := by
  sorry

theorem euclideanBound (t : Tree) (ht : binary t) (hn : 2≤leaves t) : 3*lTwoSq t+4≤(leaves t)^2 ∧ (3*lTwoSq t+4=(leaves t)^2 ↔ ∃ h, code t=code (perfect h)) := by
  sorry

theorem rootedRF (t : Tree) (ht : valid t) (hn : 2≤leaves t) : rf t+2*height t=inside t+leaves t-1 := by
  sorry

theorem binaryRF (h : ℕ) (t : Tree) (ht : binary t) (hs : leaves t=2^h) : rf t≤rf (perfect h) ∧ (rf t=rf (perfect h) ↔ code t=code (perfect h)) := by
  sorry

theorem rfMaximum (n : ℕ) (hn : 2≤n) : (∃ t, valid t ∧ leaves t=n ∧ rf t=maxRF n) ∧ ∀ t, valid t → leaves t=n → rf t≤maxRF n := by
  sorry

theorem rootSuppression : code (perfect 2)≠code (cat 4) ∧ ∃ xs ∈ orders 4, sides (proper (perfect 2)) 4=sides (catClusters xs) 4 := by
  sorry

theorem tripletFormula (t : Tree) (h : valid t) : triplets t=localTriplets t ∧ (triplets t=0 ↔ code t=code (cat (leaves t))) := by
  sorry

theorem tripletMaximum (t : Tree) (h : valid t) : triplets t≤(leaves t).choose 3 ∧ (triplets t=(leaves t).choose 3 ↔ code t=code (star (leaves t))) := by
  sorry

theorem binaryTriplets (t : Tree) (ht : binary t) : 2*triplets t≤(leaves t).choose 3 ∧ (2*triplets t=(leaves t).choose 3 ↔ ∃ h, code t=code (perfect h)) := by
  sorry

end CaterpillarMetrics
