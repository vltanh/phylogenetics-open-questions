module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.List.Nodup
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs

set_option autoImplicit false

@[expose] public section

open scoped BigOperators

namespace GallCoverageDraft

structure Gall (X : Type*) where
  hybrid : X
  left : List X
  right : List X

def validGall {X : Type*} [DecidableEq X] (taxa : Finset X) (g : Gall X) : Prop :=
  (g.hybrid :: (g.left ++ g.right)).Nodup ∧
    (g.hybrid :: (g.left ++ g.right)).toFinset = taxa

def arms {X : Type*} (left right : List X) : Multiset (List X) :=
  left ::ₘ right ::ₘ 0

def sameGall {X : Type*} (a b : Gall X) : Prop :=
  a.hybrid = b.hybrid ∧ arms a.left a.right = arms b.left b.right

def suffixClusters {X : Type*} [DecidableEq X] : List X → Finset (Finset X)
  | [] => ∅
  | [_] => ∅
  | x :: y :: xs => insert ((x :: y :: xs).toFinset) (suffixClusters (y :: xs))

inductive Topology (X : Type*) where
  | gall (hybrid : X) (sides : Multiset (List X))
  | tree (clusters : Finset (Finset X))

def chosen {X : Type*} [DecidableEq X] (Y : Finset X) (xs : List X) := xs.filter (fun x => decide (x ∈ Y))

def observeGall {X : Type*} [DecidableEq X] (g : Gall X) (selected : Finset X) : Topology X :=
  let left := g.left.filter (fun x => decide (x ∈ selected))
  let right := g.right.filter (fun x => decide (x ∈ selected))
  if g.hybrid ∈ selected ∧ (left ≠ [] ∨ right ≠ []) then
    .gall g.hybrid (arms left right)
  else .tree (insert selected (suffixClusters left ∪ suffixClusters right))

def tripleCovers {X : Type*} [DecidableEq X] (taxa : Finset X)
    (family : Finset (Finset X)) (target : X → X → X → Prop) : Prop :=
  ∀ a ∈ taxa, ∀ b ∈ taxa, ∀ c ∈ taxa, a ≠ b → a ≠ c → b ≠ c → target a b c →
    ∃ selected ∈ family, a ∈ selected ∧ b ∈ selected ∧ c ∈ selected

def partitionsTaxa {X : Type*} [DecidableEq X] (taxa : Finset X) (s : ℕ)
    (groups : List (Finset X)) : Prop :=
  groups.Pairwise Disjoint ∧ groups.toFinset.biUnion id = taxa ∧
    ∀ group ∈ groups, group.card ≤ s

def fullBinsThenRemainder {X : Type*} (s r : ℕ) (groups : List (Finset X)) : Prop :=
  ∃ bins tail, groups = bins ++ tail ∧ (∀ bin ∈ bins, bin.card = s) ∧
    (if r = 0 then tail = [] else ∃ last : Finset X, tail = [last] ∧ last.card = r)

end GallCoverageDraft
