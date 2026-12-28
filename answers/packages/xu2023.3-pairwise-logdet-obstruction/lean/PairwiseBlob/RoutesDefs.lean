module

public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Finset.Disjoint
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

@[expose] public section

noncomputable section

namespace PairwiseBlob.Network

open Finset

/-- A directed graph with a topological numbering. -/
structure DAG (V : Type) where
  edge : V → V → Prop
  rank : V → ℕ
  rises : ∀ {u v}, edge u v → rank u < rank v

variable {V : Type} [DecidableEq V]

/-- A directed path, indexed by its vertices. Acyclicity prohibits repetitions. -/
inductive Walk (G : DAG V) : V → V → Finset V → Prop
  | base (v) : Walk G v v {v}
  | step {u v w P} : Walk G u v P → G.edge v w → Walk G u w (insert w P)

def Reaches (G : DAG V) (a b : V) := ∃ P, Walk G a b P

def Route (G : DAG V) (S : V → Prop) (v : V) (P : Finset V) :=
  ∃ u, S u ∧ Walk G u v P

def Accessible (G : DAG V) (S : V → Prop) (v : V) := ∃ P, Route G S v P

def Dominates (G : DAG V) (S : V → Prop) (u v : V) :=
  ∀ ⦃P⦄, Route G S v P → u ∈ P

def Meet (G : DAG V) (S : V → Prop) (x y : V) :=
  ∀ ⦃P Q⦄, Route G S x P → Route G S y Q → ¬Disjoint P Q

def Barrier (G : DAG V) (S T : V → Prop) :=
  ∃ d, ∀ v, T v → Dominates G S d v

end PairwiseBlob.Network
