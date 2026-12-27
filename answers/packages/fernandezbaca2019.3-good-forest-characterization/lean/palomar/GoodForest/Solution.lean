import GoodForest.Contraction
import GoodForest.Triples

namespace GoodForestChallenge
open GoodForest SimpleGraph

section
variable {V : Type*} {G T : SimpleGraph V} {L : Set V}

theorem leaf_criterion (hG : G.Connected) (hi : Independent G L)
    (hne : Lᶜ.Nonempty) :
    leafCapable G L ↔ (G.induce Lᶜ).Connected := by
  exact GoodForest.leaf_criterion hG hi hne

end

section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {S B : Finset V}

theorem connector_criterion (hG : G.Connected) (hi : Independent G (S : Set V))
    (hr : ∃ r : V, r ∉ S) :
    (Core G (S : Set V) (B : Set V)).Connected ↔
      ∃ T, SpanningTree G T ∧ internal S T ⊆ B := by
  exact GoodForest.connector_criterion hG hi hr

end

section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {S B : Finset V}

theorem budget_equivalence (hG : G.Connected) (hi : Independent G (S : Set V))
    (hr : ∃ r : V, r ∉ S) (k : ℕ) :
    (∃ T, SpanningTree G T ∧ (internal S T).card ≤ k) ↔
      ∃ B : Finset V, B ⊆ S ∧ B.card ≤ k ∧
        (Core G (S : Set V) (B : Set V)).Connected := by
  exact GoodForest.budget_equivalence hG hi hr k

end

section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {S B : Finset V}

theorem weighted_budget_equivalence (hG : G.Connected)
    (hi : Independent G (S : Set V)) (hr : ∃ r : V, r ∉ S)
    (w : V → ℕ) (k : ℕ) :
    (∃ T, SpanningTree G T ∧ (∑ v ∈ internal S T, w v) ≤ k) ↔
      ∃ B : Finset V, B ⊆ S ∧ (∑ v ∈ B, w v) ≤ k ∧
        (Core G (S : Set V) (B : Set V)).Connected := by
  exact GoodForest.weighted_budget_equivalence hG hi hr w k

end

section
variable {I X : Type*} [DecidableEq I] [DecidableEq X]

theorem star_core_iff_cover (C : I → Finset X) (B : Finset I) :
    ((starProfile C).induce (selectedCore B)).Connected ↔ Covers C B := by
  exact GoodForest.star_core_iff_cover C B

end

section
variable {I X : Type*} [DecidableEq I] [DecidableEq X]

theorem star_leaf_budget_iff_cover (C : I → Finset X) (B : Finset I)
    (hc : ∀ x, ∃ i, x ∈ C i) :
    (∃ T, SpanningTree (starProfile C) T ∧ ∀ i, i ∉ B → Leaf T (Sum.inl i))
      ↔ Covers C B := by
  exact GoodForest.star_leaf_budget_iff_cover C B hc

end

section
variable {I X : Type*} [DecidableEq I] [DecidableEq X]

theorem star_cardinality_reduction [Fintype I] (C : I → Finset X)
    (hc : ∀ x, ∃ i, x ∈ C i) (k : ℕ) :
    (∃ T, SpanningTree (starProfile C) T ∧ (internalRoots T).card ≤ k) ↔
      ∃ B : Finset I, B.card ≤ k ∧ Covers C B := by
  exact GoodForest.star_cardinality_reduction C hc k

end

section
variable {I X : Type*} [DecidableEq I] [DecidableEq X]

theorem singleton_profiles_no_good_roots [Fintype I]
    {T : SimpleGraph (I ⊕ Option I)}
    (hT : SpanningTree (starProfile (fun i : I => ({i} : Finset I))) T) :
    ∀ i, ¬ Leaf T (Sum.inl i) := by
  exact GoodForest.singleton_profiles_no_good_roots hT

end

section
variable {V I : Type*} [DecidableEq I]

theorem binary_connectivity_iff (H : SimpleGraph V) (a b : I → V) (B : Finset I) :
    ((binaryDisplay H a b).induce (binaryCore B)).Connected ↔
      (linkGraph H a b B).Connected := by
  exact GoodForest.binary_connectivity_iff H a b B

end

section
variable {V I : Type*} [DecidableEq I]

theorem core_contraction_iff (H : SimpleGraph V) (a b : I → V) (B : Finset I) :
    (linkGraph H a b B).Connected ↔
      (linkGraph (⊥ : SimpleGraph H.ConnectedComponent)
        (H.connectedComponentMk ∘ a) (H.connectedComponentMk ∘ b) B).Connected := by
  exact GoodForest.core_contraction_iff H a b B

end

section
variable {V I : Type*} [DecidableEq I]

theorem binary_exact_connector_count [Fintype V]
    (H : SimpleGraph V) (a b : I → V) (A : Finset I)
    (hA : ((binaryDisplay H a b).induce (binaryCore A)).Connected) :
    (∀ B : Finset I, ((binaryDisplay H a b).induce (binaryCore B)).Connected →
      Nat.card H.ConnectedComponent ≤ B.card + 1) ∧
    (∃ B : Finset I, B ⊆ A ∧
      ((binaryDisplay H a b).induce (binaryCore B)).Connected ∧
      B.card + 1 = Nat.card H.ConnectedComponent) := by
  exact GoodForest.binary_exact_connector_count H a b A hA

end

section
variable {V I : Type*} [DecidableEq I]

theorem binary_cost_pruning [Fintype V]
    (H : SimpleGraph V) (a b : I → V) (A : Finset I)
    (hA : ((binaryDisplay H a b).induce (binaryCore A)).Connected) (w : I → ℕ) :
    ∃ B : Finset I, B ⊆ A ∧
      ((binaryDisplay H a b).induce (binaryCore B)).Connected ∧
      B.card + 1 = Nat.card H.ConnectedComponent ∧
      (∑ i ∈ B, w i) ≤ ∑ i ∈ A, w i := by
  exact GoodForest.binary_cost_pruning H a b A hA w

end



section
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G F : SimpleGraph V} {S : Finset V}

theorem forest_cost_degree (S : Finset V) (w : V → ℕ) (F : SimpleGraph V) :
    forestCost S w F = ∑ v ∈ S, w v * F.degree v := by
  exact GoodForest.forest_cost_degree S w F

theorem binary_forest_cost (hF : SpanningForest G F)
    (hd : ∀ v ∈ S, G.degree v = 2) (w : V → ℕ) :
    forestCost S w F = (∑ v ∈ S, w v) + internalCost S w F := by
  exact GoodForest.binary_forest_cost hF hd w

theorem binary_forest_minimizers (hF : SpanningForest G F)
    (hd : ∀ v ∈ S, G.degree v = 2) (w : V → ℕ) :
    (∀ T, SpanningForest G T → forestCost S w F ≤ forestCost S w T) ↔
      (∀ T, SpanningForest G T → internalCost S w F ≤ internalCost S w T) := by
  exact GoodForest.binary_forest_minimizers hF hd w

theorem cheapest_copy_allowed (marked : Sym2 V → Prop) (F : SimpleGraph V) :
    CopyAllowed marked (cheapestCopy marked) F := by
  exact GoodForest.cheapest_copy_allowed marked F

theorem cheapest_copy_cost (marked : Sym2 V → Prop) (w : Sym2 V → ℕ)
    (F : SimpleGraph V) :
    copyCost w (cheapestCopy marked) F = currentCost marked w F := by
  exact GoodForest.cheapest_copy_cost marked w F

theorem copy_cost_lower_bound (marked : Sym2 V → Prop) (w : Sym2 V → ℕ)
    (q : Sym2 V → Bool) (F : SimpleGraph V) (hq : CopyAllowed marked q F) :
    currentCost marked w F ≤ copyCost w q F := by
  exact GoodForest.copy_cost_lower_bound marked w q F hq

theorem copy_forest_minimizers (marked : Sym2 V → Prop) (w : Sym2 V → ℕ)
    (hF : SpanningForest G F) :
    (∀ T, SpanningForest G T → currentCost marked w F ≤ currentCost marked w T) ↔
      (∀ T, SpanningForest G T → ∀ q, CopyAllowed marked q T →
        copyCost w (cheapestCopy marked) F ≤ copyCost w q T) := by
  exact GoodForest.copy_forest_minimizers marked w hF

theorem live_copies_antitone {A A' S S' : Finset (Sym2 V)}
    (ha : A' ⊆ A) (hs : S ⊆ S') : liveCopies A' S' ⊆ liveCopies A S := by
  exact GoodForest.live_copies_antitone ha hs

theorem shifted_copy_cost (B : Finset (Sym2 V)) (c : Sym2 V → ℕ) :
    (∑ e ∈ B, (1 + c e)) = B.card + ∑ e ∈ B, c e := by
  exact GoodForest.shifted_copy_cost B c

end
end
section
variable {I : Type*}

theorem triple_roots_no_good {T : SimpleGraph (TripleVertex I)}
    (hT : SpanningTree (tripleProfile I) T) (i : I) :
    ¬ Leaf T (.root i) := by
  exact GoodForest.triple_roots_no_good hT i

theorem triple_cherries_no_good {F : SimpleGraph (TripleVertex I)}
    (hF : SpanningForest (tripleAfter I) F) (i : I) :
    ¬ Leaf F (.cherry i) := by
  exact GoodForest.triple_cherries_no_good hF i

end


section
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G F : SimpleGraph V} {S : Finset V}

theorem parent_edge_cost (parent : Sym2 V → V) (w : V → ℕ)
    (hf : ParentFrontier G S parent) (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    markedEdgeCost S w e = if parent e ∈ S then w (parent e) else 0 := by
  exact GoodForest.parent_edge_cost parent w hf e he

theorem parent_forest_cost (parent : Sym2 V → V) (w : V → ℕ)
    (hf : ParentFrontier G S parent) (hFG : F ≤ G) :
    currentCost (fun e => parent e ∈ S) (fun e => w (parent e)) F =
      forestCost S w F := by
  exact GoodForest.parent_forest_cost parent w hf hFG

theorem parent_copy_binary_minimizers (parent : Sym2 V → V) (w : V → ℕ)
    (hf : ParentFrontier G S parent) (hF : SpanningForest G F)
    (hd : ∀ v ∈ S, G.degree v = 2) :
    (∀ T, SpanningForest G T → internalCost S w F ≤ internalCost S w T) ↔
      (∀ T, SpanningForest G T → ∀ q, CopyAllowed (fun e => parent e ∈ S) q T →
        copyCost (fun e => w (parent e)) (cheapestCopy (fun e => parent e ∈ S)) F ≤
          copyCost (fun e => w (parent e)) q T) := by
  exact GoodForest.parent_copy_binary_minimizers parent w hf hF hd

end
end
end GoodForestChallenge
