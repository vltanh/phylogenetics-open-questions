module

public import HybridIndegree.OneForkInverse

@[expose] public section

namespace HybridIndegree

open OneFork

/-- The positive fibre is an open interval on a normal network
with a single side witness and a hybrid of outdegree one. -/
theorem one_side_interval :
    ∃ G : NormalNetwork 10,
      G.parents = oneForkParents ∧ G.observed = oneForkObserved ∧
      DirectSide G 9 2 1 5 ∧ (G.parents 9).card = 3 ∧
      (∀ v, G.toNetwork.Hybrid v ↔ v = 9) ∧ (∀ v, 9 ∈ G.parents v ↔ v = 10) ∧
      ∃ F : ForkInterval → ParentLaw G.toNetwork,
        (∀ t, (F t).probability = oneForkProbability t.val ∧
          AdmissibleWeight G.toNetwork (oneForkWeight t.val) ∧
          ∀ v, G.toNetwork.Normal v → 0 < oneForkWeight t.val v) ∧
        (∀ s t, s ≠ t → (F s).probability 9 3 ≠ (F t).probability 9 3 ∧
          oneForkWeight s.val 3 ≠ oneForkWeight t.val 3) ∧
        (∀ s t, ∀ i ∈ G.observed, ∀ j ∈ G.observed,
          treeAverageDistance G.toNetwork (F s) (oneForkWeight s.val) i j =
          treeAverageDistance G.toNetwork (F t) (oneForkWeight t.val) i j) ∧
        ∀ (s : ForkInterval) (A : ParentLaw G.toNetwork) (w : Vertex 10 → ℝ),
          AdmissibleWeight G.toNetwork w → (∀ v, G.toNetwork.Normal v → 0 < w v) →
          (∀ i ∈ G.observed, ∀ j ∈ G.observed,
            treeAverageDistance G.toNetwork A w i j =
            treeAverageDistance G.toNetwork (F s) (oneForkWeight s.val) i j) →
          ∃! t : ForkInterval, w = oneForkWeight t.val ∧
            ∀ v p, p ∈ G.parents v → A.probability v p = oneForkProbability t.val v p := by
  refine ⟨normal, rfl, rfl, direct, by decide, ?_, by decide, law,
    fun t => ⟨rfl, admissible t, strict t⟩, ?_, unchanged, fun s _ _ => complete s⟩
  · unfold Network.Hybrid
    decide
  · intro s t hst
    refine ⟨fun h => hst (Subtype.ext h), ?_⟩
    intro he
    change (1 / 4 : ℝ) / s.val = (1 / 4 : ℝ) / t.val at he
    have heq := (div_eq_div_iff (left_pos s).ne' (left_pos t).ne').mp he
    exact hst (Subtype.ext (by linarith))

end HybridIndegree
