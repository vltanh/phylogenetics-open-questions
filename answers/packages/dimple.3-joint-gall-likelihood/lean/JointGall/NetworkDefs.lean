module

public import JointGall.Model
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false

@[expose] public section

namespace JointGallDraft

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Parent sets describe a simple directed graph on a fixed labelled vertex set. -/
def directedNetwork (incoming outgoing : V → ℕ) (parents : V → Finset V) : Prop :=
  (∀ v, (parents v).card = incoming v) ∧
  (∀ u, #{v | u ∈ parents v} = outgoing u) ∧
  ∃ h : V → ℕ, ∀ v, ∀ u ∈ parents v, h u < h v

/-- At a layer boundary the load is the number of outgoing slots already occupied. -/
def usedSlots (parents : V → Finset V) (rank : V → ℕ) (k : ℕ) (u : V) :=
  #{v | rank v < k ∧ u ∈ parents v}

/-- Assign a layer, then choose parents among earlier layers without exceeding capacity. -/
def assembly (incoming outgoing : V → ℕ) (parents : V → Finset V) (rank : V → ℕ) : Prop :=
  (∀ v, rank v < Fintype.card V ∧ (parents v).card = incoming v ∧
    ∀ u ∈ parents v, rank u < rank v) ∧
  (∀ k u, usedSlots parents rank k u ≤ outgoing u) ∧
  (∀ u, usedSlots parents rank (Fintype.card V) u = outgoing u)

/-- An occupied edge either resolves a specified pair or contains all lineages.
The label is the outgroup of the resolved pair. -/
inductive Encounter (E : Type*)
  | pair (edge : E) (outgroup : Fin 3)
  | triple (edge : E)

variable {E : Type*}

noncomputable def nextProb (q : E → ℝ) (u : Fin 3) (x : ℝ) : Encounter E → ℝ
  | .pair e v => (1-q e) * (if u = v then 1 else 0) + q e * x
  | .triple e => (1-q e ^ 3) / 3 + q e ^ 3 * x

/-- Conditional probability with the routing choices of every lineage fixed. -/
noncomputable def routed (q : E → ℝ) (u : Fin 3) : List (Encounter E) → ℝ
  | [] => 1/3
  | e :: es => nextProb q u (routed q u es) e

/-- Average over a list of independent choices. A repeated index uses the same
parameter, with a fresh Bernoulli draw. -/
noncomputable def average {I : Type*} (p : I → ℝ) :
    List I → (List Bool → ℝ) → ℝ
  | [], f => f []
  | i :: is, f => p i * average p is (fun b => f (true :: b)) +
      (1-p i) * average p is (fun b => f (false :: b))

noncomputable def triplet {I : Type*} (p : I → ℝ) (q : E → ℝ)
    (coins : List I) (paths : List Bool → List (Encounter E)) (u : Fin 3) : ℝ :=
  average p coins (fun bs => routed q u (paths bs))

/-- Encounters for the hybrid cherry. The pendant ordinary tip has index zero. -/
def cherryPaths (bits : List Bool) : List (Encounter Unit) :=
  match bits with
  | [a,b] =>
    let first : Encounter Unit := .pair () 0
    if a && b then [first,first]
    else if !a && !b then [first,first,.triple ()]
    else [first,.pair () (if a then 1 else 2)]
  | _ => []

end JointGallDraft
