import Mathlib

/-! Finite empirical posterior and asymmetric per-branch loss.
The novel proof source is uncompiled. Standard finite-set and graph
representations are used explicitly; no complexity assumption is an axiom. -/

-- BEGIN SHARED DEFINITIONS
namespace LossThreshold
open scoped BigOperators

structure Posterior (I B : Type*) [Fintype I] [DecidableEq B] where
  state : I → Finset B
  mass : I → ℚ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

def marginal {I B : Type*} [Fintype I] [DecidableEq B]
    (P : Posterior I B) (b : B) : ℚ :=
  ∑ i, P.mass i * if b ∈ P.state i then 1 else 0

def branchLoss {B : Type*} [DecidableEq B] (a : ℚ)
    (chosen truth : Finset B) (b : B) : ℚ :=
  if b ∈ chosen then (if b ∈ truth then 0 else a)
  else (if b ∈ truth then 1 - a else 0)

def loss {B : Type*} [Fintype B] [DecidableEq B] (a : ℚ)
    (chosen truth : Finset B) : ℚ := ∑ b, branchLoss a chosen truth b

def risk {I B : Type*} [Fintype I] [Fintype B] [DecidableEq B]
    (P : Posterior I B) (a : ℚ) (chosen : Finset B) : ℚ :=
  ∑ i, P.mass i * loss a chosen (P.state i)

def baseline {I B : Type*} [Fintype I] [Fintype B] [DecidableEq B]
    (P : Posterior I B) (a : ℚ) : ℚ :=
  ∑ b, (1 - a) * marginal P b

def gain {I B : Type*} [Fintype I] [Fintype B] [DecidableEq B]
    (P : Posterior I B) (a : ℚ) (chosen : Finset B) : ℚ :=
  ∑ b, if b ∈ chosen then marginal P b - a else 0

def positiveBranches {I B : Type*} [Fintype I] [Fintype B] [DecidableEq B]
    (P : Posterior I B) (a : ℚ) : Finset B :=
  Finset.univ.filter fun b => a < marginal P b

def Compatible {X : Type*} [DecidableEq X] (A B : Finset X) : Prop :=
  Disjoint A B ∨ A ⊆ B ∨ B ⊆ A

def Hierarchy {X : Type*} [DecidableEq X] (H : Finset (Finset X)) : Prop :=
  (H : Set (Finset X)).Pairwise Compatible

/-- One outgroup plus K dummy taxa, K private taxa per vertex, and pair markers. -/
abbrev Taxon (V : Type*) (K : ℕ) := Fin (K+1) ⊕ ((V × Fin K) ⊕ (V × V))

noncomputable def cluster {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (K : ℕ) (v : V) : Finset (Taxon V K) := by
  classical
  exact Finset.univ.filter fun t => match t with
    | Sum.inl _ => False
    | Sum.inr (Sum.inl (u, _)) => u = v
    | Sum.inr (Sum.inr (u, w)) => G.Adj u w ∧ (u = v ∨ w = v)

noncomputable def encode {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (K : ℕ) (S : Finset V) : Finset (Finset (Taxon V K)) :=
  S.image (cluster G K)

def Independent {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ¬ G.Adj v w

noncomputable def selected {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (K : ℕ) (H : Finset (Finset (Taxon V K))) : Finset V := by
  classical
  exact Finset.univ.filter fun v => cluster G K v ∈ H

noncomputable def encodedPosterior {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (P : Posterior I V) :
    Posterior I (Finset (Taxon V K)) where
  state i := encode G K (P.state i)
  mass := P.mass
  nonneg := P.nonneg
  total := P.total

/-- An odd-path internal selection, including its two endpoint constraints. -/
def pathOK : Bool → List Bool → Bool → Prop
  | a, [], b => ¬ (a = true ∧ b = true)
  | a, c :: cs, b => ¬ (a = true ∧ c = true) ∧ pathOK c cs b

def ones (s : List Bool) : ℕ := s.count true

def bit (b : Bool) : ℕ := if b then 1 else 0

/-- Ordered internal edges: each undirected edge is counted twice. -/
def internalEdges {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Finset (V × V) :=
  (S.product S).filter fun e => G.Adj e.1 e.2

def cleaned {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  S \ (internalEdges G S).image Prod.fst

def penalizedScore {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (base : ℕ) (S : Finset V) : ℤ :=
  base + (S.card : ℤ) - (internalEdges G S).card

def centroidScore {I B : Type*} [Fintype I] [Fintype B] [DecidableEq B]
    (P : Posterior I B) (gamma : ℚ) (S : Finset B) : ℚ :=
  ∑ b, if b ∈ S then gamma * marginal P b else 1 - marginal P b

def centroidBaseline {I B : Type*} [Fintype I] [Fintype B] [DecidableEq B]
    (P : Posterior I B) : ℚ := ∑ b, (1 - marginal P b)

end LossThreshold
-- END SHARED DEFINITIONS
