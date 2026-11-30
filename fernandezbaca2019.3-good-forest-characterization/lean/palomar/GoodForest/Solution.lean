import GoodForest.Contraction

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

end GoodForestChallenge
