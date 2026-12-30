module

public import Nanuq.Algorithm.Consistency

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace SequenceQuartets

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open PhyloNetwork PhyloNetwork.Level1 Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}

/-- Some displayed rooted tree groups the taxa in P away from x. -/
def supports (N : RootedNetwork V E X) (P : Finset X) (x : X) : Prop :=
  ∃ c : N.ParentChoice, ∃ v, P ⊆ N.displayedCluster c v ∧ x ∉ N.displayedCluster c v

/-- A pair occurs against each outside taxon, possibly under different parent choices. -/
def retains (T : Finset X → X → Prop) (s : QuartetTree X) : Prop :=
  ∃ P ∈ s.val, ∀ x ∈ s.taxa \ P, T P x

/-- A topology call from rooted triple support. A star signals missing evidence. -/
def resolve (T : Finset X → X → Prop) (q : Finset X) : QuartetClass X :=
  if h : ∃! s, s ∈ treesOn q ∧ retains T s then .tree h.choose
  else if h : ∃! s, s ∈ treesOn q ∧ ¬ retains T s then .cycle h.choose
  else .star

/-- A triple fixed by an arc whose descendants can vary on other taxa. -/
def Anchor (N : RootedNetwork V E X) (q : Finset X) : Prop :=
  ∃ P ⊆ q, P.card = 2 ∧ ∃ z ∈ q, ∃ e, (∀ x ∈ P, N.Dominates e x) ∧ ¬ N.IsBelow e z

end SequenceQuartets
