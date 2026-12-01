import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find

/-! Finite incidence graphs.  Edges are distinguishable and have two endpoints;
there is no direction in the walk semantics.  The core theorem therefore also
allows parallel edges.  Phylogenetic applications use simple loopless graphs.

The cycle condition below is a literal condition on walks, not an assumed
parsimony inequality.  A simple path avoiding its closing edge forms a cycle.
An ordinary block partition satisfies this condition.
-/
namespace BlockParsimony

open scoped BigOperators

structure Incidence (V E : Type*) where
  tail : E → V
  head : E → V

variable {V E B C : Type*}

def Joins (N : Incidence V E) (e : E) (u v : V) : Prop :=
  (N.tail e = u ∧ N.head e = v) ∨ (N.tail e = v ∧ N.head e = u)

inductive Walk (N : Incidence V E) : V → V → Type _
  | nil (u : V) : Walk N u u
  | cons {u v w : V} (e : E) (h : Joins N e u v) (p : Walk N v w) : Walk N u w

namespace Walk
variable {N : Incidence V E} {u v : V}

def vertices : {u v : V} → Walk N u v → List V
  | _, _, .nil u => [u]
  | u, _, .cons _ _ p => u :: vertices p

def edges [DecidableEq E] : {u v : V} → Walk N u v → Finset E
  | _, _, .nil _ => ∅
  | _, _, .cons e _ p => insert e (edges p)

def IsPath (p : Walk N u v) : Prop := p.vertices.Nodup

end Walk

variable [DecidableEq E]

/-- Ordinary walk connectivity. Loop erasure below supplies simple paths. -/
def Spans (N : Incidence V E) (S : Finset E) : Prop :=
  ∀ u v, ∃ p : Walk N u v, p.edges ⊆ S

/-- Every simple cycle has one label.  It is enough to present the cycle as a
closing edge and a simple path that avoids that edge. -/
def CycleRespecting (N : Incidence V E) (label : E → B) : Prop :=
  ∀ e (p : Walk N (N.tail e) (N.head e)), p.IsPath → e ∉ p.edges →
    ∀ f ∈ p.edges, label f = label e

variable [DecidableEq B] [DecidableEq C]

def piece (S : Finset E) (label : E → B) (b : B) : Finset E :=
  S.filter (fun e => label e = b)

def changes (N : Incidence V E) (S : Finset E) (x : V → C) : Finset E :=
  S.filter (fun e => x (N.tail e) ≠ x (N.head e))

def score (N : Incidence V E) (S : Finset E) (x : V → C) : ℕ :=
  (changes N S x).card

def localScore (N : Incidence V E) (S : Finset E) (label : E → B)
    (b : B) (x : V → C) : ℕ := score N (piece S label b) x

/-- A feasible coloring can constrain any vertices, and can allow multiple
states.  A wildcard leaf allows every state; unobserved internal vertices do too. -/
def Colorings (allowed : V → Set C) := {x : V → C // ∀ v, x v ∈ allowed v}

noncomputable def minimum {A : Type*} [Nonempty A] (f : A → ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ n, ∃ a : A, f a = n from ⟨f (Classical.choice inferInstance),
    Classical.choice inferInstance, rfl⟩)

noncomputable def parsimony (N : Incidence V E) (S : Finset E)
    (allowed : V → Set C) [Nonempty (Colorings allowed)] : ℕ :=
  minimum (fun x : Colorings allowed => score N S x.val)

def Members (family : Finset (Finset E)) := {S : Finset E // S ∈ family}

noncomputable def softScore (N : Incidence V E) (family : Finset (Finset E))
    (allowed : V → Set C) [Nonempty (Members family)]
    [Nonempty (Colorings allowed)] : ℕ :=
  minimum (fun z : Members family × Colorings allowed => score N z.1.val z.2.val)

noncomputable def alignmentScore {I : Type*} [Fintype I]
    (N : Incidence V E) (S : Finset E) (allowed : I → V → Set C)
    [∀ i, Nonempty (Colorings (allowed i))] (weight : I → ℕ) : ℕ :=
  ∑ i, weight i * parsimony N S (allowed i)

noncomputable def independentScore {I : Type*} [Fintype I]
    (N : Incidence V E) (family : Finset (Finset E))
    [Nonempty (Members family)] (allowed : I → V → Set C)
    [∀ i, Nonempty (Colorings (allowed i))] (weight : I → ℕ) : ℕ :=
  ∑ i, weight i * softScore N family (allowed i)

noncomputable def commonScore {I : Type*} [Fintype I]
    (N : Incidence V E) (family : Finset (Finset E))
    [Nonempty (Members family)] (allowed : I → V → Set C)
    [∀ i, Nonempty (Colorings (allowed i))] (weight : I → ℕ) : ℕ :=
  minimum (fun S : Members family => alignmentScore N S.val allowed weight)

/-- Exactly one incoming edge is selected at each nonroot vertex. -/
def SelectsParents (N : Incidence V E) (root : V) (S : Finset E) : Prop :=
  (∀ e ∈ S, N.head e ≠ root) ∧
  (∀ v, v ≠ root → ∃ e ∈ S, N.head e = v) ∧
  (∀ e ∈ S, ∀ f ∈ S, N.head e = N.head f → e = f)

noncomputable def incoming [Fintype E] (N : Incidence V E) (v : V) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => N.head e = v)

noncomputable def reticulations [Fintype V] [Fintype E] (N : Incidence V E) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => 2 ≤ (incoming N v).card)

noncomputable def pieceReticulations [Fintype V] [Fintype E]
    (N : Incidence V E) (label : E → B) (b : B) : Finset V := by
  classical
  exact reticulations N ∩ (piece Finset.univ label b).image N.head

end BlockParsimony
