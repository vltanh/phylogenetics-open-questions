module

public import TreeThresholds.Model

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft
open Finset Relation

variable {X V : Type*} [DecidableEq X]

def single (x : X) : Label X := ⟨{x},by simp⟩

def Listed (i : Input X) (p q : Label X) : Prop :=
  Raw i p q ∨ (p,q) ∈ i.incomparable ∨ (p,q) ∈ i.comparable

def Support (i : Input X) (p : Label X) : Prop :=
  (∃ x, p = single x) ∨ ∃ q, Listed i p q ∨ Listed i q p

def Tests (i : Input X) (le : Label X → Label X → Prop) : Prop :=
  (∀ p q, Raw i p q → le p q ∧ (le q p ↔ Returning i p q)) ∧
  (∀ p q, (p,q) ∈ i.incomparable → ¬ le p q ∧ ¬ le q p) ∧
  ∀ p q, (p,q) ∈ i.comparable → le p q ∨ le q p

abbrev Profile (X : Type*) := Label X → Finset X

def ClosedAt (i : Input X) (μ : Profile X) (s : Finset X) : Prop :=
  ∀ p, Support i p → p.val ⊆ s → μ p ⊆ s

structure Admissible (i : Input X) (μ : Profile X) : Prop where
  endpoints : ∀ p, Support i p → p.val ⊆ μ p
  leaves : ∀ x, μ (single x) = {x}
  closed : ∀ p, Support i p → ClosedAt i μ (μ p)
  tests : Tests i (fun p q => μ p ⊆ μ q)

structure Diagram (X V : Type*) where
  edge : V → V → Prop
  rank : V → ℕ
  lower : ∀ {u v}, edge u v → rank v < rank u
  leaf : X → V
  labels : Function.Injective leaf
  sinks : ∀ v, (¬ ∃ w, edge v w) ↔ ∃ x, leaf x = v

namespace Diagram

abbrev Reach (G : Diagram X V) := ReflTransGen G.edge

def Common (G : Diagram X V) (p : Label X) (v : V) : Prop :=
  ∀ x ∈ p.val, G.Reach v (G.leaf x)

def Least (G : Diagram X V) (p : Label X) (v : V) : Prop :=
  G.Common p v ∧ ∀ w, G.Common p w → G.Reach w v

def Minimal (G : Diagram X V) (p : Label X) (v : V) : Prop :=
  G.Common p v ∧ ∀ w, G.Common p w → G.Reach v w → v = w

def Realizes (G : Diagram X V) (i : Input X) : Prop :=
  ∃ l : Label X → V, (∀ p, Support i p → G.Least p (l p)) ∧
    Tests i (fun p q => G.Reach (l q) (l p))

structure LocalOn (G : Diagram X V) (U : Label X → Prop) (μ : Profile X)
    (C : V → Finset X) (l : Label X → V) : Prop where
  leaf : ∀ x, C (G.leaf x) = {x}
  shrink : ∀ u v, G.edge u v → C v ⊆ C u
  marked : ∀ p, U p → C (l p) = μ p
  cover : ∀ v p, U p → p.val ⊆ C v → v ≠ l p →
    ∃ u, G.edge v u ∧ p.val ⊆ C u

abbrev Local (G : Diagram X V) (i : Input X) := G.LocalOn (Support i)

def Expands (G : Diagram X V) (i : Input X) : Prop :=
  ∃ μ, Admissible i μ ∧ ∃ C l, G.Local i μ C l

def Rooted (G : Diagram X V) : Prop := ∃ r, ∀ v, G.Reach r v

def Branches (G : Diagram X V) : Prop :=
  ∀ u, (∃ x, G.leaf x = u) ∨ ∃ v w, v ≠ w ∧ G.edge u v ∧ G.edge u w ∧
    ∀ z, G.edge u z → z = v ∨ z = w

end Diagram

inductive Plus (i : Input X) : Label X → Label X → Prop
  | seed {p q} : Raw i p q → Plus i p q
  | refl {p} : Support i p → Plus i p p
  | trans {p q s} : Plus i p q → Plus i q s → Plus i p s
  | cross {p q u v} : Support i p → p.val ⊆ u.val ∪ v.val →
      Plus i u q → Plus i v q → Plus i p q

def Residual (i : Input X) : Prop :=
  (∀ p x, Raw i p (single x) → p = single x) ∧
  (∀ p q, Raw i p q → ¬ Returning i p q → ¬ Plus i q p) ∧
  ∀ p q, (p,q) ∈ i.incomparable → ¬ Plus i p q ∧ ¬ Plus i q p

namespace Proof

variable [Fintype X]

noncomputable def seedProfile (i : Input X) (p : Label X) : Finset X := by
  classical
  exact univ.filter fun x => Plus i (single x) p

end Proof

end TreeThresholdsDraft
