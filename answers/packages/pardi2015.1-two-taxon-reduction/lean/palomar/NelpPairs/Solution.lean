import NelpPairs.Defs

namespace NelpPairsChallenge
open NelpPairs

variable {n m k : ℕ}

theorem branch_retained (N : Network n m) (hFree : FunnelFree N)
    (v : Vert n) (x : Fin m)
    (branch : ∃ a b, a ≠ b ∧ arc N.graph v a ∧ arc N.graph v b)
    (descendant : ∃ p, follows N.graph v (N.labels x) p) :
    ∃ y, y ≠ x ∧
      (∃ a b, ∃ P Q : WeightedPath n,
        a ≠ b ∧ arc N.graph v a ∧ arc N.graph v b ∧
        follows N.graph a (N.labels x) P ∧ follows N.graph b (N.labels y) Q ∧
        ∀ w, visited a P w → ¬ visited b Q w) ∧
      ∀ R, PairReduction N x y R → v ∈ R.graph.vertices := by
  sorry

theorem restriction_observation (N : Network n m) (x y : Fin m) (hxy : x ≠ y) :
    (∃ R, PairReduction N x y R) ∧
    (∀ R, PairReduction N x y R →
      ∀ h p q, PairDisplay R 0 1 h p q ↔ PairDisplay N x y h p q) ∧
    ∀ h p q, PairDisplay N x y h p q ↔ ∃ D, Displays N D ∧
      h = D.2 x y ∧ p = D.1 x - h ∧ q = D.1 y - h := by
  sorry

theorem nelp_detected_by_pairs (N : Network n m) (hFree : FunnelFree N) :
    (Nelp N ↔ ∀ x y R, PairReduction N x y R → Nelp R) ∧
    (¬ Nelp N → ∃ x y, x ≠ y ∧
      ∀ R, PairReduction N x y R → ¬ Nelp R) := by
  sorry

theorem mixed_reduces_to_two (N : Network n m) (M : Network k m)
    (hN : FunnelFree N) (hM : FunnelFree M)
    (hMix : ¬ Nelp N ∧ Nelp M) (hObs : Indistinguishable N M) :
    ∃ x y, ∃ (P : Network n 2) (Q : Network k 2),
      PairReduction N x y P ∧ PairReduction M x y Q ∧
      ¬ Nelp P ∧ Nelp Q ∧ Indistinguishable P Q := by
  sorry

theorem rectangular_rigidity (N : Network n 2) (hFree : FunnelFree N)
    (hRect : Rectangular N) :
    TreeTopology N ∧
    ∀ (M : Network k 2), FunnelFree M → Indistinguishable N M → Isomorphic N M := by
  sorry

theorem tree_side_distinguishes (N : Network n m) (M : Network k m)
    (hN : FunnelFree N) (hM : FunnelFree M) (hObs : Indistinguishable N M)
    (hTree : TreeTopology N ∨ TreeTopology M ∨
      ∀ x y R, PairReduction N x y R → Rectangular R) :
    Nelp N ↔ Nelp M := by
  sorry

theorem integer_witness (N : Network n m) (M : Network k m)
    (hN : FunnelFree N) (hM : FunnelFree M)
    (hMix : ¬ Nelp N ∧ Nelp M) (hObs : Indistinguishable N M) :
    let d := sizeLengths N + sizeLengths M
    ∃ (N' : Network n m) (M' : Network k m),
      sameShape N N' ∧ sameShape M M' ∧ FunnelFree N' ∧ FunnelFree M' ∧
      ¬ Nelp N' ∧ Nelp M' ∧ Indistinguishable N' M' ∧
      integerLengths N' d ∧ integerLengths M' d := by
  sorry

end NelpPairsChallenge
