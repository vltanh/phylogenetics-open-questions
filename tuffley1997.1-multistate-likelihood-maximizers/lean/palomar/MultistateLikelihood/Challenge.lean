module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-! # Complete multistate likelihood optimizer classification

This standalone problem uses actual graph connected components and an explicit
independent-cut, uniform-component-colour probability law. On trees this is the
standard random-cluster representation of the symmetric model (Casanellas and
Steel, 2017, Proposition 2). The published model-equivalence theorem is background;
it is not an axiom or a target of this submission. All target statements concern
the concrete law defined below. Only the target proofs are intentionally omitted.
-/

@[expose] public section
noncomputable section
open Finset SimpleGraph
open scoped BigOperators

-- BEGIN SHARED DEFINITIONS
namespace MultistateLikelihood
universe u
section MixtureDefinitions
variable {E : Type*} [Fintype E] [DecidableEq E]

noncomputable def bernoulliWeight (q : E → ℝ) (D : Finset E) : ℝ :=
  (∏ e ∈ D, q e) * ∏ e ∈ Dᶜ, (1 - q e)

noncomputable def mixture (q : E → ℝ) (f : Finset E → ℝ) : ℝ :=
  ∑ D : Finset E, bernoulliWeight q D * f D

noncomputable def forced (q : E → ℝ) : Finset E :=
  Finset.univ.filter (fun e => q e = 1)

noncomputable def possible (q : E → ℝ) : Finset E :=
  Finset.univ.filter (fun e => 0 < q e)

end MixtureDefinitions

attribute [local instance] Classical.propDecidable
variable {V : Type u} [Fintype V] [DecidableEq V]

def cutGraph (G : SimpleGraph V) (D : Finset G.edgeSet) : SimpleGraph V :=
  G.deleteEdges (Subtype.val '' (D : Set G.edgeSet))

def occupied (G : SimpleGraph V) (L : Finset V) : Finset G.ConnectedComponent := by
  classical
  exact L.image G.connectedComponentMk

def occupiedCount (G : SimpleGraph V) (L : Finset V) : ℕ := (occupied G L).card

def Compatible {r : ℕ} (G : SimpleGraph V) (L : Finset V) (χ : V → Fin r) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, G.Reachable x y → χ x = χ y

def componentMass {r : ℕ} (G : SimpleGraph V) (L : Finset V) (χ : V → Fin r)
    (c : G.ConnectedComponent) : ℝ := by
  classical
  exact ∑ a : Fin r, if (∀ x ∈ L, G.connectedComponentMk x = c → χ x = a)
    then (r : ℝ)⁻¹ else 0

def forestProbability {r : ℕ} (G : SimpleGraph V) (L : Finset V) (χ : V → Fin r) : ℝ := by
  classical
  exact ∏ c ∈ occupied G L, componentMass G L χ c

def minimumBlocks {r : ℕ} (G : SimpleGraph V) (L : Finset V) (χ : V → Fin r) : ℕ :=
  sInf {k | ∃ D : Finset G.edgeSet,
      Compatible (cutGraph G D) L χ ∧ occupiedCount (cutGraph G D) L = k}

def resetKernel {r : ℕ} (q : ℝ) (a b : Fin r) : ℝ :=
  (if a = b then 1 - q else 0) + q * (r : ℝ)⁻¹

def likelihood {r : ℕ} (G : SimpleGraph V) (L : Finset V) (χ : V → Fin r)
    (q : G.edgeSet → ℝ) : ℝ := by
  classical
  exact mixture q (fun D => forestProbability (cutGraph G D) L χ)

def maximumLikelihood {r : ℕ} (G : SimpleGraph V) (L : Finset V) (χ : V → Fin r) : ℝ :=
  ((r : ℝ)⁻¹) ^ minimumBlocks G L χ

end MultistateLikelihood
-- END SHARED DEFINITIONS

namespace MultistateLikelihoodChallenge
universe u
open MultistateLikelihood
attribute [local instance] Classical.propDecidable
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem likelihood_le_maximum {r : ℕ} (hr : 2 ≤ r) (G : SimpleGraph V)
    (L : Finset V) (χ : V → Fin r) (q : G.edgeSet → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) :
    likelihood G L χ q ≤ maximumLikelihood G L χ := by
  sorry

theorem likelihood_eq_maximum_iff {r : ℕ} (hr : 2 ≤ r) (G : SimpleGraph V)
    (L : Finset V) (χ : V → Fin r) (q : G.edgeSet → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) :
    likelihood G L χ q = maximumLikelihood G L χ ↔
      Compatible (cutGraph G (forced q)) L χ ∧
      occupiedCount (cutGraph G (forced q)) L = minimumBlocks G L χ ∧
      occupiedCount (cutGraph G (possible q)) L = minimumBlocks G L χ := by
  sorry

theorem maximumLikelihood_attained {r : ℕ} (hr : 2 ≤ r) (G : SimpleGraph V)
    (L : Finset V) (χ : V → Fin r) :
    ∃ q : G.edgeSet → ℝ, (∀ e, 0 ≤ q e ∧ q e ≤ 1) ∧
      likelihood G L χ q = maximumLikelihood G L χ := by
  sorry

theorem global_maximizer_iff {r : ℕ} (hr : 2 ≤ r) (G : SimpleGraph V)
    (L : Finset V) (χ : V → Fin r) (q : G.edgeSet → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) :
    (∀ q' : G.edgeSet → ℝ, (∀ e, 0 ≤ q' e ∧ q' e ≤ 1) →
      likelihood G L χ q' ≤ likelihood G L χ q) ↔
      Compatible (cutGraph G (forced q)) L χ ∧
      occupiedCount (cutGraph G (forced q)) L = minimumBlocks G L χ ∧
      occupiedCount (cutGraph G (possible q)) L = minimumBlocks G L χ := by
  sorry

end MultistateLikelihoodChallenge
