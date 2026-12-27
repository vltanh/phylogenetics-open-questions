import NelpPairs.Counterexample
import NelpPairs.Results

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
  exact NelpPairs.branch_retained N hFree v x branch descendant

theorem restriction_observation (N : Network n m) (x y : Fin m) (hxy : x ≠ y) :
    (∃ R, PairReduction N x y R) ∧
    (∀ R, PairReduction N x y R →
      ∀ h p q, PairDisplay R 0 1 h p q ↔ PairDisplay N x y h p q) ∧
    ∀ h p q, PairDisplay N x y h p q ↔ ∃ D, Displays N D ∧
      h = D.2 x y ∧ p = D.1 x - h ∧ q = D.1 y - h := by
  exact NelpPairs.restriction_observation N x y hxy

theorem nelp_detected_by_pairs (N : Network n m) (hFree : FunnelFree N) :
    (Nelp N ↔ ∀ x y R, PairReduction N x y R → Nelp R) ∧
    (¬ Nelp N → ∃ x y, x ≠ y ∧
      ∀ R, PairReduction N x y R → ¬ Nelp R) := by
  exact NelpPairs.nelp_detected_by_pairs N hFree

theorem mixed_reduces_to_two (N : Network n m) (M : Network k m)
    (hN : FunnelFree N) (hM : FunnelFree M)
    (hMix : ¬ Nelp N ∧ Nelp M) (hObs : Indistinguishable N M) :
    ∃ x y, ∃ (P : Network n 2) (Q : Network k 2),
      PairReduction N x y P ∧ PairReduction M x y Q ∧
      ¬ Nelp P ∧ Nelp Q ∧ Indistinguishable P Q := by
  exact NelpPairs.mixed_reduces_to_two N M hN hM hMix hObs

theorem rectangular_rigidity (N : Network n 2) (hFree : FunnelFree N)
    (hRect : Rectangular N) :
    TreeTopology N ∧
    ∀ (M : Network k 2), FunnelFree M → Indistinguishable N M → Isomorphic N M := by
  exact NelpPairs.rectangular_rigidity N hFree hRect

theorem tree_side_distinguishes (N : Network n m) (M : Network k m)
    (hN : FunnelFree N) (hM : FunnelFree M) (hObs : Indistinguishable N M)
    (hTree : TreeTopology N ∨ TreeTopology M ∨
      ∀ x y R, PairReduction N x y R → Rectangular R) :
    Nelp N ↔ Nelp M := by
  exact NelpPairs.tree_side_distinguishes N M hN hM hObs hTree

theorem integer_witness (N : Network n m) (M : Network k m)
    (hN : FunnelFree N) (hM : FunnelFree M)
    (hMix : ¬ Nelp N ∧ Nelp M) (hObs : Indistinguishable N M) :
    let d := sizeLengths N + sizeLengths M
    ∃ (N' : Network n m) (M' : Network k m),
      sameShape N N' ∧ sameShape M M' ∧ FunnelFree N' ∧ FunnelFree M' ∧
      ¬ Nelp N' ∧ Nelp M' ∧ Indistinguishable N' M' ∧
      integerLengths N' d ∧ integerLengths M' d := by
  exact NelpPairs.integer_witness N M hN hM hMix hObs

theorem simultaneous_maxima {n : ℕ} (N : Network n 2) (hf : FunnelFree N) :
    (TreeTopology N ↔ Rectangular N) ∧
    (Rectangular N ↔ ∃ h p q, PairDisplay N 0 1 h p q ∧
      ∀ d a b, PairDisplay N 0 1 d a b → d ≤ h ∧ a ≤ p ∧ b ≤ q) := by
  exact NelpPairs.simultaneous_maxima N hf

theorem integer_reweight (N : Network n m) (M : Network k m) (hObs : Indistinguishable N M) :
    let d := sizeLengths N + sizeLengths M
    ∃ (N' : Network n m) (M' : Network k m),
      sameShape N N' ∧ sameShape M M' ∧
      (FunnelFree N' ↔ FunnelFree N) ∧ (FunnelFree M' ↔ FunnelFree M) ∧
      (Nelp N' ↔ Nelp N) ∧ (Nelp M' ↔ Nelp M) ∧ Indistinguishable N' M' ∧
      integerLengths N' d ∧ integerLengths M' d := by
  exact NelpPairs.Arith.integer_reweight N M hObs

theorem survives {N : Network n m} {p q : WeightedPath n} (hFree : FunnelFree N) (x : Fin m)
    (hp : follows N.graph N.graph.root (N.labels x) p)
    (hq : follows N.graph N.graph.root (N.labels x) q)
    (e : pathLength p = pathLength q) (ne : p ≠ q) :
    ∃ y, x ≠ y ∧ ∀ R, PairReduction N x y R →
      ∃ a b, follows R.graph R.graph.root (R.labels 0) a ∧
        follows R.graph R.graph.root (R.labels 0) b ∧ pathLength a = pathLength p ∧
        pathLength b = pathLength q ∧ a ≠ b := by
  exact NelpPairs.Trace.survives hFree x hp hq e ne

open scoped Classical

theorem display_rows (w : Mixed.Params) :
    ∀ b, ∃ N : Network 7 2, N.graph = Mixed.graph w b ∧ N.labels = Mixed.tips ∧
      FunnelFree N ∧ ∀ h p q, PairDisplay N 0 1 h p q ↔ Mixed.spectrum w h p q := by
  exact NelpPairs.display_rows w

theorem mixed_pair (w : Mixed.Params) :
    ∃ N M : Network 7 2,
      N.graph = Mixed.graph w false ∧ M.graph = Mixed.graph w true ∧
      N.labels = Mixed.tips ∧ M.labels = Mixed.tips ∧
      FunnelFree N ∧ FunnelFree M ∧ Indistinguishable N M ∧ Nelp N ∧ ¬ Nelp M := by
  exact NelpPairs.mixed_pair w

theorem small_counterexample :
    ∃ N M : Network 7 2, FunnelFree N ∧ FunnelFree M ∧ Indistinguishable N M ∧
      Nelp N ∧ ¬ Nelp M ∧
      (∀ u v, (N.graph.weights u v).card ≤ 1) ∧
      (M.graph.weights 0 1 = {1,2}) ∧
      (∀ u v, (u,v) ≠ (0,1) → (M.graph.weights u v).card ≤ 1) ∧
      (∀ u v l, l ∈ N.graph.weights u v ∨ l ∈ M.graph.weights u v → l = 1 ∨ l = 2) := by
  exact NelpPairs.small_counterexample

end NelpPairsChallenge
