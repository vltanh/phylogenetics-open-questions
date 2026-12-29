module

public import ThreeBlob.NetworkDefs

@[expose] public section

noncomputable section

open Finset Relation
open scoped Classical

namespace ThreeBlob

abbrev Node := Fin 7
abbrev Arc := Fin 7
abbrev StarNode := Fin 5
abbrev StarArc := Fin 4

def triangle : Network Node Arc where
  root := 0
  tip := ![4,5,6]
  injective := by unfold Function.Injective; decide
  tail := ![0,0,1,1,2,2,3]
  head := ![1,6,2,3,3,5,4]
  rank := Fin.val
  step := by decide
  source := by decide
  final := by decide
  live := by decide
  pick := fun v b => (![0,0,2,(if b then 4 else 3),6,5,1] : Node → Arc) v
  enters := by decide
  onto := by decide
  binary := by decide +kernel

def starTree : Network StarNode StarArc where
  root := 0
  tip := ![2,3,4]
  injective := by unfold Function.Injective; decide
  tail := ![0,0,1,1]
  head := ![1,4,2,3]
  rank := Fin.val
  step := by decide
  source := by decide
  final := by decide
  live := by decide
  pick := fun v _ => (![0,0,2,3,1] : StarNode → StarArc) v
  enters := by decide
  onto := by decide
  binary := by decide +kernel

def rawTriangle : Bool → RawTree Node Port
  | false => .fork 0 (.fork 1 (.unary 3 (.tip 4 0)) (.unary 2 (.tip 5 1))) (.tip 6 2)
  | true => .fork 0 (.unary 1 (.fork 2 (.unary 3 (.tip 4 0)) (.tip 5 1))) (.tip 6 2)

def rawStar : RawTree StarNode Port :=
  .fork 0 (.fork 1 (.tip 2 0) (.tip 3 1)) (.tip 4 2)

def chosenEdges {V E : Type*} [Fintype V] [DecidableEq V]
    (N : Network V E) (s : V → Bool) : Finset (V × V) :=
  (univ.erase N.root).image (fun v => (N.parent s v,v))

def Tree.labels {α : Type*} [DecidableEq α] : Tree α → Finset α
  | .tip a => {a}
  | .fork u v => u.labels ∪ v.labels

def Tree.clusters {α : Type*} [DecidableEq α] : Tree α → Finset (Finset α)
  | .tip a => {{a}}
  | .fork u v => insert (u.labels ∪ v.labels) (u.clusters ∪ v.clusters)

def displays {α : Type*} [DecidableEq α] (T : Tree α) (a b c d : α) : Prop :=
  ∃ A ∈ T.clusters, (a ∈ A ∧ b ∈ A ∧ c ∉ A ∧ d ∉ A) ∨ (a ∉ A ∧ b ∉ A ∧ c ∈ A ∧ d ∈ A)

def quartetCF {α : Type*} [DecidableEq α] (T : Tree α) (a b c d : α) : ℝ :=
  if displays T a b c d then 1 else 0

def displayedCF {α : Type*} [DecidableEq α] (g : ℝ)
    (f : Port → Tree α) (a b c d : α) : ℝ :=
  twoMean g (quartetCF ((rawTriangle false).reduce.graft f) a b c d)
    (quartetCF ((rawTriangle true).reduce.graft f) a b c d)

end ThreeBlob
