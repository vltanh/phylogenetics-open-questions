module

public import FoldingGap.OutputDefs

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

variable {I S V : Type}

/-- Membership in the descendant set of a vertex z in a switching.
Parents on the same side can be chosen independently at each vertex. -/
structure Side (N : Graph V S) (z : V) (F : V → Prop) : Prop where
  stem : ¬F N.root
  start : F z
  select : ∀ v, v ≠ N.root → v ≠ z → ∃ p, Arc N p v ∧ (F p ↔ F v)

structure Switching (N : Graph V S) (A : V → V → Prop) : Prop where
  use : ∀ p q, A p q → Arc N p q
  parent : ∀ q, q ≠ N.root → ∃! p, A p q

def Cluster (N : Graph V S) (C : Finset S) :=
  ∃ z F, Side N z F ∧ ∀ a, F (N.leaf a) ↔ a ∈ C

def Three (a b c : S) := a ≠ b ∧ a ≠ c ∧ b ≠ c

def Shows (N : Graph V S) (a b c : S) := Three a b c ∧
  ∃ z F, Side N z F ∧ F (N.leaf a) ∧ F (N.leaf b) ∧ ¬ F (N.leaf c)

namespace Gene
abbrev under (T : Gene I S) := Relation.ReflTransGen T.step

def outside (T : Gene I S) (i : I) (a : S) :=
  ∃ j, a ∈ T.buds j ∧ ¬ T.under i j

def triple (T : Gene I S) (a b c : S) := Three a b c ∧
  ∃ i, a ∈ T.colors i ∧ b ∈ T.colors i ∧ T.outside i c

def informative (T : Gene I S) (a b c : S) := Three a b c ∧
  ∃ i, T.spec i ∧ ∃ j ∈ T.branch i, a ∈ T.colors j ∧ b ∈ T.colors j ∧
    (c ∈ T.buds i ∨ ∃ k ∈ T.branch i, j ≠ k ∧ c ∈ T.colors k)

end Gene

def Covers (T : Gene I S) (N : Graph V S) :=
  ∀ a b c, T.informative a b c → Shows N a b c

end FoldingGap
