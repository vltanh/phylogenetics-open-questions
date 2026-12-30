module

public import SparseClades.CompareDefs

@[expose] public section
noncomputable section
namespace SparseCladesChallenge
open Finset

variable {α : Type*} [DecidableEq α]

/-- The outside contexts whose outgroup set contains c. -/
def contexts (U A : Finset α) (c : α) : Family α :=
  (U \ A).powerset.filter fun C => c ∈ C

def pairMass (S : Family α) (p : Table α) (a c : α) : ℝ :=
  ∑ D ∈ S, if a ∈ D ∧ c ∈ D then p D else 0

/-- Ordinary STAR pairwise distance, for distinct a and c. -/
def starDistance (U : Finset α) (S : Family α) (p : Table α) (a c : α) : ℝ :=
  2 * (U.card - pairMass S p a c)

def treeDistance (U : Finset α) (T : Family α) (a c : α) : ℝ :=
  2 * ((U.card : ℝ) - (T.filter (fun D => a ∈ D ∧ c ∈ D)).card)

/-- Every nontrivial set compatible with the hierarchy belongs to it. -/
def MaximalTree (S H : Family α) : Prop :=
  H ⊆ S ∧ Laminar H ∧ ∀ A ∈ S, (∀ B ∈ H, Compatible A B) → A ∈ H

/-- Strict fit of ordinary STAR distances to each displayed rooted triple ac|b. -/
def StarFit (U : Finset α) (S H : Family α) (p : Table α) : Prop :=
  ∀ B ∈ H, ∀ a ∈ B, ∀ c ∈ B, a ≠ c → ∀ b ∈ U, b ∉ B →
    starDistance U S p a c < starDistance U S p b c

/-- Population conditions for an exact binary species hierarchy. -/
structure StarModel (U : Finset α) (S H : Family α) (p : Table α) : Prop where
  members : S ⊆ universeClades U
  binary : MaximalTree S H
  fit : StarFit U S H p
  positive : ∀ A ∈ H, 0 < p A
  safe : ∀ A ∈ S, A ∉ H → p A ≤ (1 : ℝ)/3
  zero : ∀ A ∈ H, ∀ C a b, Admissible U A C a b → invariant S p A C a b = 0

end SparseCladesChallenge
