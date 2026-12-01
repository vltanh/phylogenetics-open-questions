import Mathlib

/-! Local switching definitions and finite-word laws.
No graph-reconstruction or identifiability theorem is assumed here. -/

namespace ConverseDomain

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

def ValidChoice (P : V → Finset V) (root : V) (c : V → V) : Prop :=
  ∀ v, v ≠ root → c v ∈ P v

def Keeps (root : V) (c : V → V) (u v : V) : Prop :=
  v ≠ root ∧ c v = u

/-- Every switching keeps both root arcs and avoids an unlabelled nonroot leaf.
For a binary rooted network the original leaves are exactly the vertices with
no children. This definition is the explicit degree condition, not a definition
of graph isomorphism or of identifiability. -/
def AllSwitchingsDomain (P : V → Finset V) (root : V) : Prop :=
  (∀ c, ValidChoice P root c → ∀ v, root ∈ P v → c v = root) ∧
  (∀ c, ValidChoice P root c → ∀ u, u ≠ root → (∃ v, u ∈ P v) →
    ∃ v, Keeps root c u v)

/-- Tree-child at every nonroot internal vertex, and no root--reticulation arc. -/
def LocalCriterion (P : V → Finset V) (root : V) : Prop :=
  (∀ v, root ∈ P v → P v = {root}) ∧
  (∀ u, u ≠ root → (∃ v, u ∈ P v) → ∃ v, P v = {u})

section Words

variable {S A : Type*} [Fintype S]

def tailLaw (T : S → S → ℝ) (E : S → A → ℝ) : List A → S → ℝ
  | [], _ => 1
  | a :: w, s => ∑ t, T s t * E t a * tailLaw T E w t

def wordLaw (π : S → ℝ) (T : S → S → ℝ) (E : S → A → ℝ) : List A → ℝ
  | [] => 1
  | a :: w => ∑ s, π s * E s a * tailLaw T E w s

end Words

end ConverseDomain
