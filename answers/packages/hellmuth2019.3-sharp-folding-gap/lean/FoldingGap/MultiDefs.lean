module

public import FoldingGap.ClusterDefs

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

/-- Adjacency lists in a multigraph record arc multiplicities. -/
structure Multi {V S : Type} (N : Graph V S) : Prop where
  multiplicity : ∀ u v, (N.children u).count v = (N.parents v).count u
  increases : ∀ u v, Arc N u v → N.rank u < N.rank v
  root_parents : N.parents N.root = []
  root_children : N.children N.root = [N.top]
  top_parents : N.parents N.top = [N.root]
  top_branches : 2 ≤ (N.children N.top).length
  leaf_injective : Function.Injective N.leaf
  leaf_parents : ∀ s, (N.parents (N.leaf s)).length = 1
  leaf_children : ∀ s, N.children (N.leaf s) = []
  degrees : ∀ v, v = N.root ∨ (∃ s, v = N.leaf s) ∨
    ((N.parents v).length = 1 ∧ 2 ≤ (N.children v).length) ∨
    (2 ≤ (N.parents v).length ∧ (N.children v).length = 1)

structure Mode where
  parallel : Bool
  terminal : Bool
  display : Bool

def Admits {I S V : Type} (m : Mode) (T : Gene I S) (N : Graph V S) :=
  (Valid N ∨ (m.parallel = true ∧ Multi N)) ∧ Reconciles T N ∧
  (m.terminal = true → Terminal N) ∧ (m.display = true → Covers T N)

abbrev Star (S : Type) := Option (Option S)

def starNet (S : Type) [Fintype S] : Graph (Star S) S where
  root := none
  top := some none
  leaf a := some (some a)
  children
    | none => [some none]
    | some none => (univ.toList : List S).map (fun a => some (some a))
    | some (some _) => []
  parents
    | none => []
    | some none => [none]
    | some (some _) => [some none]
  rank
    | none => 0
    | some none => 1
    | some (some _) => 2

end FoldingGap
