import GoodForest.QuotientCount

namespace GoodForest
open SimpleGraph

variable {V I : Type*} [DecidableEq I]

/-- Contracting each core component preserves every selected-label connectivity question. -/
theorem core_contraction_iff (H : SimpleGraph V) (a b : I → V) (B : Finset I) :
    (linkGraph H a b B).Connected ↔
      (linkGraph (⊥ : SimpleGraph H.ConnectedComponent)
        (H.connectedComponentMk ∘ a) (H.connectedComponentMk ∘ b) B).Connected := by
  classical
  let K := linkGraph H a b B
  let q := H.connectedComponentMk
  let Q := linkGraph (⊥ : SimpleGraph H.ConnectedComponent) (q ∘ a) (q ∘ b) B
  have hHK : H ≤ K := fun _ _ h => Or.inl h
  have surj : Function.Surjective q := Quot.mk_surjective
  choose rep hrep using surj
  have same : ∀ x, H.Reachable x (rep (q x)) := by
    intro x
    exact ConnectedComponent.exact (hrep (q x)).symm
  have projectStep : ∀ ⦃x y⦄, K.Adj x y → Q.Reachable (q x) (q y) := by
    intro x y hxy
    rcases hxy with hxy | ⟨_, i, hi, hxy⟩
    · have he := ConnectedComponent.sound hxy.reachable
      rw [he]
      exact Reachable.rfl
    · by_cases he : q x = q y
      · rw [he]; exact Reachable.rfl
      · apply SimpleGraph.Adj.reachable
        refine Or.inr ⟨he, i, hi, ?_⟩
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
  have linkReach : ∀ i ∈ B, K.Reachable (a i) (b i) := by
    intro i hi
    by_cases he : a i = b i
    · rw [he]; exact Reachable.rfl
    · exact (show K.Adj (a i) (b i) from Or.inr ⟨he, i, hi, Or.inl ⟨rfl, rfl⟩⟩).reachable
  have liftStep : ∀ ⦃c d⦄, Q.Adj c d → K.Reachable (rep c) (rep d) := by
    intro c d hcd
    rcases hcd with hf | ⟨_, i, hi, hcd⟩
    · exact False.elim hf
    · rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ((same (a i)).mono hHK).symm.trans
          ((linkReach i hi).trans ((same (b i)).mono hHK))
      · exact ((same (b i)).mono hHK).symm.trans
          ((linkReach i hi).symm.trans ((same (a i)).mono hHK))
  constructor
  · intro hK
    haveI : Nonempty H.ConnectedComponent := hK.nonempty.map q
    refine ⟨fun c d => ?_⟩
    simpa only [hrep c, hrep d] using
      reachable_map_steps q projectStep (hK (rep c) (rep d))
  · intro hQ
    haveI : Nonempty V := SimpleGraph.nonempty_connectedComponent_iff.mp hQ.nonempty
    refine ⟨fun x y => ?_⟩
    exact ((same x).mono hHK).trans
      ((reachable_map_steps rep liftStep (hQ (q x) (q y))).trans
        ((same y).mono hHK).symm)

/-- Complete quantitative binary connector theorem, including contraction of arbitrary cores. -/
theorem binary_exact_connector_count [Fintype V]
    (H : SimpleGraph V) (a b : I → V) (A : Finset I)
    (hA : ((binaryDisplay H a b).induce (binaryCore A)).Connected) :
    (∀ B : Finset I, ((binaryDisplay H a b).induce (binaryCore B)).Connected →
      Nat.card H.ConnectedComponent ≤ B.card + 1) ∧
    (∃ B : Finset I, B ⊆ A ∧
      ((binaryDisplay H a b).induce (binaryCore B)).Connected ∧
      B.card + 1 = Nat.card H.ConnectedComponent) := by
  classical
  letI := Fintype.ofFinite H.ConnectedComponent
  let qa := H.connectedComponentMk ∘ a
  let qb := H.connectedComponentMk ∘ b
  have equivalence : ∀ B : Finset I,
      ((binaryDisplay H a b).induce (binaryCore B)).Connected ↔
      (linkGraph (⊥ : SimpleGraph H.ConnectedComponent) qa qb B).Connected := by
    intro B
    exact (binary_connectivity_iff H a b B).trans (core_contraction_iff H a b B)
  constructor
  · intro B hB
    simpa only [Nat.card_eq_fintype_card] using
      quotient_connector_lower_bound qa qb B ((equivalence B).mp hB)
  · obtain ⟨B, hBA, hBT, hcard, _⟩ :=
      quotient_prune_with_cost qa qb A ((equivalence A).mp hA) (fun _ => 0)
    refine ⟨B, hBA, (equivalence B).mpr hBT.connected, ?_⟩
    simpa only [Nat.card_eq_fintype_card] using hcard

theorem binary_cost_pruning [Fintype V]
    (H : SimpleGraph V) (a b : I → V) (A : Finset I)
    (hA : ((binaryDisplay H a b).induce (binaryCore A)).Connected) (w : I → ℕ) :
    ∃ B : Finset I, B ⊆ A ∧
      ((binaryDisplay H a b).induce (binaryCore B)).Connected ∧
      B.card + 1 = Nat.card H.ConnectedComponent ∧
      (∑ i ∈ B, w i) ≤ ∑ i ∈ A, w i := by
  classical
  letI := Fintype.ofFinite H.ConnectedComponent
  have hQ := (core_contraction_iff H a b A).mp ((binary_connectivity_iff H a b A).mp hA)
  obtain ⟨B, hBA, hBT, hcard, hcost⟩ :=
    quotient_prune_with_cost (H.connectedComponentMk ∘ a)
      (H.connectedComponentMk ∘ b) A hQ w
  refine ⟨B, hBA, ?_, ?_, hcost⟩
  · exact (binary_connectivity_iff H a b B).mpr
      ((core_contraction_iff H a b B).mpr hBT.connected)
  · simpa only [Nat.card_eq_fintype_card] using hcard

end GoodForest
