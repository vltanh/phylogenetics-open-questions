import RootedEdgeSupport.Defs

open RootedEdgeSupport

namespace RootedEdgeSupportChallenge

universe u v w

theorem orientation_unique {V : Type u} {adjacent p q : V → V → Prop}
    {depth : V → ℕ}
    (hp : ∀ x y, p x y ↔ awayFromEntry adjacent depth x y)
    (hq : ∀ x y, q x y ↔ awayFromEntry adjacent depth x y) :
    p = q := by
  funext x y
  exact propext ((hp x y).trans (hq x y).symm)

theorem rooted_metric {R : Type u} {S : Type v} {P : Type w} (M : MarkerModel R S P) :
    IsNatMetric (rootDistance M) := by
  sorry

theorem rooting_distance_one {R : Type u} {S : Type v} {P : Type w} (M : MarkerModel R S P)
    {r s : R} (different : r ≠ s) (same : M.project r = M.project s) :
    rootDistance M r s = 1 := by
  sorry

theorem marked_move_distance_one {R : Type u} {S : Type v} {P : Type w} (M : MarkerModel R S P)
    {r s : R} (different : r ≠ s) (step : M.graph.adjacent (M.mark r) (M.mark s)) :
    rootDistance M r s = 1 := by
  sorry

theorem projected_metric {R : Type u} {S : Type v} {P : Type w} [DecidableEq R] (M : MarkerModel R S P) :
    IsNatMetric (projectedDistance M) := by
  sorry

theorem projected_move_distance_one {R : Type u} {S : Type v} {P : Type w} [DecidableEq R]
    (M : MarkerModel R S P) {r s : R} (different : r ≠ s)
    (step : M.unmarkedGraph.adjacent (M.project r) (M.project s)) :
    projectedDistance M r s = 1 := by
  sorry

theorem caterpillar_nakhleh (n : ℕ) (hn : 4 ≤ n) :
    CrownTree.nakhlehNoDuplicates (CrownTree.terminalNNI n false)
      (CrownTree.terminalNNI n true) = n - 1 := by
  sorry

theorem cycle_key_symmetry {A : Type u} [DecidableEq A] (blocks : List (Finset A))
    (nonempty : blocks ≠ []) (hybrid : Option (Finset A)) (ends : Finset (Finset A))
    (i : ℕ) :
    cycleKey (blocks.rotate i) hybrid ends = cycleKey blocks hybrid ends ∧
      cycleKey blocks.reverse hybrid ends = cycleKey blocks hybrid ends := by
  sorry

theorem placement_keys_injective {V : Type u} {A : Type v} [DecidableEq A]
    (ring : V → List (Finset A)) (hybrid : V → Option (Finset A))
    (distinctBlobs : Function.Injective (fun v => (ring v).toFinset))
    (nonempty : ∀ v, ring v ≠ []) :
    Function.Injective (placementKey ring hybrid) := by
  sorry


theorem matching_key_count {E : Type u} {F : Type v} {K : Type w}
    [DecidableEq E] [DecidableEq F] [DecidableEq K]
    (reference : Finset E) (sample : Finset F) (refKey : E → K) (sampleKey : F → K)
    (injectiveRef : Set.InjOn refKey (↑reference : Set E))
    (injectiveSample : Set.InjOn sampleKey (↑sample : Set F)) :
    (∀ pairs : Finset (E × F), goodMatching reference sample refKey sampleKey pairs →
      pairs.card ≤ (keys reference refKey ∩ keys sample sampleKey).card) ∧
    (∃ pairs : Finset (E × F), goodMatching reference sample refKey sampleKey pairs ∧
      pairs.card = (keys reference refKey ∩ keys sample sampleKey).card) := by
  sorry

theorem edge_support_sum {E : Type u} {B : Type v} {K : Type w}
    [DecidableEq K] (reference : Finset E) (refKey : E → K)
    (injectiveRef : Set.InjOn refKey (↑reference : Set E))
    (indices : Finset B) (weights : B → ℚ) (samples : B → Finset K)
    (nonneg : ∀ b ∈ indices, 0 ≤ weights b) (positive : 0 < ∑ b ∈ indices, weights b) :
    (∑ e ∈ reference, edgeSupport indices weights samples (refKey e)) =
      (∑ b ∈ indices, weights b * ((keys reference refKey ∩ samples b).card : ℚ)) /
        (∑ b ∈ indices, weights b) := by
  sorry

end RootedEdgeSupportChallenge
