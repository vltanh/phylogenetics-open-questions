module

public import CharacterAnchors.Witnesses
public import CharacterAnchors.Isolated

set_option autoImplicit false

@[expose] public section

namespace CharacterAnchors

open Finset Relation

namespace Witness

def internal : Network 6 := {
  root := 0
  arcs := {(0,1),(0,2),(0,4),(1,3),(2,3),(3,5),(4,5)}
  observed := univ
  mutated := ![∅,{0},{1},{0,1},{2},{2}]
  origin := ![∅,{0},{1},∅,{2},∅]
}

set_option maxRecDepth 4000 in
lemma internal_graph : ShortGraph internal ![0,1,1,2,2,3] := by
  unfold ShortGraph Timed Normal Children Parents Arc
  decide +kernel

set_option maxRecDepth 4000 in
lemma internal_sites : MutationalAxioms internal := by
  unfold MutationalAxioms Normal Hybrid Parents Arc
  decide +kernel

lemma only_sites (v : Fin 6) (i : ℕ) (hi : i ∈ internal.mutated v) :
    i = 0 ∨ i = 1 ∨ i = 2 := by
  have sub : ∀ v, internal.mutated v ⊆ {0,1,2} := by decide +kernel
  simpa using sub v hi

lemma internal_isolated : Isolated internal 3 1 2 := by
  intro i j h
  obtain ⟨v,hv⟩ := h.1
  have ih := only_sites v i (mem_support.mp hv.1).2
  have jh := only_sites v j (mem_support.mp hv.2).2
  rcases ih with rfl|rfl|rfl <;> rcases jh with rfl|rfl|rfl
  all_goals first | decide +kernel | exact absurd h (by unfold Cross; decide +kernel)

end Witness

open Witness

set_option maxRecDepth 4000 in
theorem internalExample :
    ∃ N : Network 6, ∃ x p q : Fin 6, SimpleHomoplasy N ∧ AtMostTwo N ∧ PositiveNormals N ∧
      Isolated N x p q ∧ (∃ i j, Cross (support N i) (support N j)) ∧
      (∀ y ∈ N.observed, privateSites N y = ∅) ∧ p ≠ q ∧ Hybrid N x ∧
      Parents N x = {p,q} ∧ ¬ Leaf N x := by
  refine ⟨internal,3,1,2,⟨short_graph internal_graph,internal_sites⟩,
    ?_,?_,internal_isolated,⟨0,1,?_⟩,?_⟩
  · unfold AtMostTwo Parents
    decide +kernel
  · unfold PositiveNormals Normal Parents
    decide +kernel
  · unfold Cross
    decide +kernel
  unfold Hybrid Parents Leaf
  decide +kernel

end CharacterAnchors
