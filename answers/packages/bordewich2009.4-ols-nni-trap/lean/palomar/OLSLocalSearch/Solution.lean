import OLSLocalSearch.Challenge

namespace OLSLocalSearchSolution
open OLSLocalSearch

variable {n : ℕ}

theorem ols_fit_unique (hn : 3 ≤ n) (W : TopologyTree n) (d : Distance n) :
    ∃! l : Lengths W, OLSFit W d l := by
  sorry

theorem nni_score_difference (hn : 4 ≤ n) (W U : TopologyTree n) (d : Distance n)
    (hSymm : ∀ i j, d i j = d j i) (x y a b c f : Vertex n)
    (move : NNIAt W U x y a b)
    (hx : Adjacent W.edges x c) (hy : Adjacent W.edges y f)
    (hcx : c ≠ y ∧ c ≠ a) (hfy : f ≠ x ∧ f ≠ b) :
    let A := side W c x
    let B := side W a x
    let C := side W b y
    let D := side W f y
    score U d - score W d = center d A C B D - center d A B C D := by
  sorry

theorem shared_split_nni_worsens (hn : 4 ≤ n) (T W U : TopologyTree n)
    (l : Lengths T) (hpos : ∀ e : ↥T.edges, internalEdge e.val → 0 < l e) (x y a b : Vertex n)
    (move : NNIAt W U x y a b) (split : displays T (side W x y)) :
    score W (induce T l) < score U (induce T l) := by
  sorry

theorem degree_four_descent (hn : 4 ≤ n) (T W : TopologyTree n) (l : Lengths T)
    (hpos : ∀ e : ↥T.edges, internalEdge e.val → 0 < l e) (hCons : separateDisagreements T W) :
    (¬ sameTopology T W → ∃ U, NNI W U ∧
      score U (induce T l) < score W (induce T l)) ∧
    (∀ U, NNI W U → score U (induce T l) < score W (induce T l) →
      separateDisagreements T U) := by
  sorry

theorem additive_nni_trap :
    ∃ T W : TopologyTree 454, fixturePartitions T W ∧ ¬ sameTopology T W ∧
      (∀ U, NNI W U → score W (induce T (fixtureLengths T)) <
        score U (induce T (fixtureLengths T))) ∧
      ∀ U, ¬ sameTopology T U → score T (induce T (fixtureLengths T)) <
        score U (induce T (fixtureLengths T)) := by
  sorry

theorem unrestricted_spr_escape (T W : TopologyTree 454) (hFixture : fixturePartitions T W) :
    ∃ U, SPR W U ∧
      score U (induce T (fixtureLengths T)) - score W (induce T (fixtureLengths T)) =
        -(47950252181 : ℝ) / 3544769844 := by
  sorry

theorem bounded_pruned_side_trap (b : ℕ) :
    ∃ T W : TopologyTree (454 * (b + 1)), ∃ l : Lengths T,
      (∀ e, 0 < l e) ∧ ¬ sameTopology T W ∧
      (∀ U, NNI W U → score W (induce T l) < score U (induce T l)) ∧
      ∀ U R, R.card ≤ b → fixesOutside W U R → ¬ sameTopology W U →
        score W (induce T l) < score U (induce T l) := by
  sorry

end OLSLocalSearchSolution
