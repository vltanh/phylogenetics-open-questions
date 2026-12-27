module

public import CharacterAnchors.FiniteCheck
public import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

@[expose] public section

namespace CharacterAnchors

open Finset Relation

namespace Witness

def first : Network 8 := {
  root := 0
  arcs := {(0,1),(1,2),(1,4),(1,5),(2,3),(4,6),(5,7),(3,6),(2,7)}
  observed := {0,1,3,4,5,6,7}
  mutated := ![∅,{0},{0,2},{0,1,2},{0,3},{0,4},{1,3},{2,4}]
  origin := ![∅,{0},{2},{1},{3},{4},∅,∅]
}

def second : Network 8 := {
  root := 0
  arcs := {(0,1),(1,2),(1,4),(1,5),(2,3),(4,6),(5,7),(2,6),(3,7)}
  observed := {0,1,3,4,5,6,7}
  mutated := ![∅,{0},{0,1},{0,1,2},{0,3},{0,4},{1,3},{2,4}]
  origin := ![∅,{0},{1},{2},{3},{4},∅,∅]
}

def active : Network 8 := {
  root := 0
  arcs := {(0,1),(0,2),(1,3),(2,3),(1,4),(2,4),(0,5),(0,6),(5,7),(6,7)}
  observed := univ
  mutated := ![∅,{2},{3},{2,3},{2,3},{0},{1},{0,1}]
  origin := ![∅,{2},{3},∅,∅,{0},{1},∅]
}

def inactive : Network 9 := {
  root := 0
  arcs := {(0,1),(0,2),(1,3),(2,3),(1,4),(2,4),(0,8),(8,7),(8,6),(4,6),(7,5),(3,5)}
  observed := {0,1,2,3,4,5,6,7}
  mutated := ![∅,{2},{3},{2,3},{2,3},{0},{1},{0,1},{1}]
  origin := ![∅,{2},{3},∅,∅,∅,∅,{0},{1}]
}

def stack : Network 6 := {
  root := 0
  arcs := {(0,1),(0,2),(0,4),(1,3),(2,3),(3,5),(4,5)}
  observed := univ
  mutated := ![∅,{2},{3},{0,2,3},{1},{0,1,2,3}]
  origin := ![∅,{2},{3},{0},{1},∅]
}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma first_graph : ShortGraph first ![0,1,2,3,3,2,4,4] := by
  unfold ShortGraph Timed Normal Children Parents Arc
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma first_sites : MutationalAxioms first := by
  unfold MutationalAxioms Normal Hybrid Parents Arc
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma first_positive : PositiveNormals first ∧ AtMostTwo first := by
  unfold PositiveNormals AtMostTwo Normal Parents
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma second_graph : ShortGraph second ![0,1,2,3,2,3,4,4] := by
  unfold ShortGraph Timed Normal Children Parents Arc
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma second_sites : MutationalAxioms second := by
  unfold MutationalAxioms Normal Hybrid Parents Arc
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma second_positive : PositiveNormals second ∧ AtMostTwo second := by
  unfold PositiveNormals AtMostTwo Normal Parents
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma active_graph : ShortGraph active ![0,1,1,2,2,1,1,2] := by
  unfold ShortGraph Timed Normal Children Parents Arc
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma active_sites : MutationalAxioms active := by
  unfold MutationalAxioms Normal Hybrid Parents Arc
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma active_positive : PositiveNormals active ∧ AtMostTwo active := by
  unfold PositiveNormals AtMostTwo Normal Parents
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma inactive_graph : ShortGraph inactive ![0,1,1,3,2,4,4,3,2] := by
  unfold ShortGraph Timed Normal Children Parents Arc
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma inactive_sites : MutationalAxioms inactive := by
  unfold MutationalAxioms Normal Hybrid Parents Arc
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma inactive_positive : PositiveNormals inactive ∧ AtMostTwo inactive := by
  unfold PositiveNormals AtMostTwo Normal Parents
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma stack_graph : ShortGraph stack ![0,1,1,2,2,3] := by
  unfold ShortGraph Timed Normal Children Parents Arc
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma stack_sites : MutationalAxioms stack := by
  unfold MutationalAxioms Normal Hybrid Parents Arc
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma stack_positive : PositiveNormals stack ∧ AtMostTwo stack := by
  unfold PositiveNormals AtMostTwo Normal Parents
  decide +kernel

end Witness

open Witness

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem hiddenParentAmbiguity :
    ∃ N₁ N₂ : Network 8, ∃ x p q u : Fin 8, ∃ i j : ℕ,
      SimpleHomoplasy N₁ ∧ SimpleHomoplasy N₂ ∧
      PositiveNormals N₁ ∧ PositiveNormals N₂ ∧
      AtMostTwo N₁ ∧ AtMostTwo N₂ ∧
      SeparatedParents N₁ ∧ SeparatedParents N₂ ∧
      ParentalLoss N₁ ∧ ParentalLoss N₂ ∧ Temporal N₁ ∧ Temporal N₂ ∧
      N₁.observed = N₂.observed ∧ u ∉ N₁.observed ∧
      (∀ v ∈ N₁.observed, N₁.mutated v = N₂.mutated v) ∧
      Leaf N₁ x ∧ Leaf N₂ x ∧
      support N₁ i = {x, p} ∧ support N₁ j = {x, q} ∧
      Parents N₁ x = {p, q} ∧ Parents N₂ x = {u, q} ∧ p ≠ u := by
  refine ⟨first,second,6,3,4,2,1,3,⟨short_graph first_graph,first_sites⟩,
    ⟨short_graph second_graph,second_sites⟩,first_positive.1,second_positive.1,
    first_positive.2,second_positive.2,?_,?_,?_,?_,timedTemporal first_graph,
    timedTemporal second_graph,?_⟩
  · unfold SeparatedParents Normal Hybrid Parents Arc
    decide +kernel
  · unfold SeparatedParents Normal Hybrid Parents Arc
    decide +kernel
  · unfold ParentalLoss Hybrid Parents Arc
    decide +kernel
  · unfold ParentalLoss Hybrid Parents Arc
    decide +kernel
  unfold Leaf
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem hybridParentExample :
    ∃ N : Network 6, ∃ x p q : Fin 6, SimpleHomoplasy N ∧
      PositiveNormals N ∧ AtMostTwo N ∧ ActiveParents N ∧
      LabeledFork N x p q ∧ TerminalFork N x p q ∧
      Hybrid N p ∧ ¬ SeparatedParents N ∧ ¬ ParentalLoss N := by
  refine ⟨stack,5,3,4,⟨short_graph stack_graph,stack_sites⟩,
    stack_positive.1,stack_positive.2,?_,⟨?_,?_,?_,⟨0,?_⟩,⟨1,?_⟩,?_⟩,?_⟩
  · unfold ActiveParents Hybrid Parents Arc
    decide +kernel
  all_goals try unfold TerminalFork SeparatedParents ParentalLoss Leaf Normal Hybrid Parents Arc
  all_goals repeat' apply And.intro
  all_goals decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem activityAmbiguity :
    ∃ A : Network 8, ∃ B : Network 9, ∃ x p q : Fin 8,
      SimpleHomoplasy A ∧ SimpleHomoplasy B ∧ PositiveNormals A ∧ PositiveNormals B ∧
      AtMostTwo A ∧ AtMostTwo B ∧
      B.observed = A.observed.image Fin.castSucc ∧
      (∀ v ∈ A.observed, B.mutated v.castSucc = A.mutated v) ∧
      ActiveParents A ∧ ¬ ActiveParents B ∧
      LabeledFork A x p q ∧ LabeledFork B x.castSucc p.castSucc q.castSucc ∧
      TerminalFork A x p q ∧ Normal B x.castSucc ∧ ¬ Leaf B x.castSucc := by
  refine ⟨active,inactive,7,5,6,⟨short_graph active_graph,active_sites⟩,
    ⟨short_graph inactive_graph,inactive_sites⟩,active_positive.1,inactive_positive.1,
    active_positive.2,inactive_positive.2,?_,?_,?_,?_,
    ⟨?_,?_,?_,⟨0,?_⟩,⟨1,?_⟩,?_⟩,⟨?_,?_,?_,⟨0,?_⟩,⟨1,?_⟩,?_⟩,?_⟩
  all_goals try unfold ActiveParents Hybrid Parents Arc
  all_goals try unfold TerminalFork Leaf Normal Hybrid Parents
  all_goals decide +kernel

end CharacterAnchors
