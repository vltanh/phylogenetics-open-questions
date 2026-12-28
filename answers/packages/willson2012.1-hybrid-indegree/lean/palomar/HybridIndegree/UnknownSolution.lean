module

public import HybridIndegree.Solution
public import HybridIndegree.PrivateForks

@[expose] public section

namespace HybridIndegreeChallenge

open HybridIndegree

theorem external_rows_recover_inheritance {n : ℕ} {G : NormalNetwork n} {h : Vertex n}
    (A : ParentLaw G.toNetwork) {w : Vertex n → ℝ}
    (hw : AdmissibleWeight G.toNetwork w) (hh : 2 ≤ (G.parents h).card)
    (S : ObservationSystem G h)
    (hdet : (S.matrix (treeAverageDistance G.toNetwork A w)).det ≠ 0) :
    S.recover (treeAverageDistance G.toNetwork A w) = fun p => A.probability h p.val := by
  exact HybridIndegree.external_rows_recover_inheritance A hw hh S hdet

theorem unknown_inheritance_from_observed_rank {n : ℕ} (G : NormalNetwork n)
    (A A' : ParentLaw G.toNetwork) {w w' : Vertex n → ℝ}
    (hw : AdmissibleWeight G.toNetwork w) (hw' : AdmissibleWeight G.toNetwork w')
    (S : ∀ h, 2 ≤ (G.parents h).card → ObservationSystem G h)
    (hdet : ∀ h hh, ((S h hh).matrix (treeAverageDistance G.toNetwork A w)).det ≠ 0)
    (hobs : ∀ x ∈ G.observed, ∀ y ∈ G.observed,
      treeAverageDistance G.toNetwork A w x y = treeAverageDistance G.toNetwork A' w' x y) :
    w = w' ∧ ∀ h p, p ∈ G.parents h → A.probability h p = A'.probability h p := by
  exact HybridIndegree.unknown_inheritance_from_observed_rank G A A' hw hw' S hdet hobs

theorem unknown_inheritance_from_private_forks {n : ℕ} (G : NormalNetwork n)
    (A A' : ParentLaw G.toNetwork) {w w' : Vertex n → ℝ}
    (hw : AdmissibleWeight G.toNetwork w) (hw' : AdmissibleWeight G.toNetwork w')
    (F : ∀ h, 2 ≤ (G.parents h).card → PrivateForkFamily G h)
    (hpos : ∀ h hh i, 0 < w ((F h hh).fork i))
    (hobs : ∀ x ∈ G.observed, ∀ y ∈ G.observed,
      treeAverageDistance G.toNetwork A w x y = treeAverageDistance G.toNetwork A' w' x y) :
    w = w' ∧ ∀ h p, p ∈ G.parents h → A.probability h p = A'.probability h p := by
  exact HybridIndegree.unknown_inheritance_from_private_forks G A A' hw hw' F hpos hobs

end HybridIndegreeChallenge
