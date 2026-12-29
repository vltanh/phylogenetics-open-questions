module

public import GallCoverage.IdealDefs

set_option autoImplicit false

@[expose] public section

namespace GallCoverageDraft

open Finset

/-- A branching vertex of the guide. Its ports are the exits below it.
An experiment specifies occupied ports. Words contain the shapes of
one-exit blobs. -/
structure Site (A P O U R : Type*) where
  spur : A → P → P → List U
  clearSpur : ∀ a p, ∃ q, p ≠ q ∧ spur a p q = []
  tail : A → P → P → List U
  single : A → P → List U
  suffix : ∀ a p q, p ≠ q → ∃ u, single a p = u ++ tail a p q
  longest : ∀ a p, ∃ q, p ≠ q ∧ single a p = tail a p q
  core : A → O → R
  anchor : O → P
  stem : A → O → List U
  down : R → O → List U
  decompose : ∀ a o, single a (anchor o) = stem a o ++ down (core a o) o
  extract : ∀ a b, core a = core b → ∀ p q, p ≠ q → tail a p q = tail b p q

variable {A P O U R : Type*}

def Site.view (s : Site A P O U R) (a : A) (o : O) : R × List U :=
  (s.core a o, s.stem a o)

/-- Equations for two networks whose observations agree. The words below
each child entry have already been cancelled. -/
structure Context (s : Site A P O U R) (a b : A) (c d : P → List U) where
  pair : ∀ p q, p ≠ q → s.spur a p q ++ c p = s.spur b p q ++ d p
  path : ∀ p q, p ≠ q → s.tail a p q ++ c p = s.tail b p q ++ d p
  core : c = d → ∀ o, s.core a o = s.core b o

/-- A family of expansions of one guide. Each entry of the branch table
selects a simple topology, and a word on each exit records hidden unary blobs. -/
structure Assembly (W I U Z : Type*) (A P O R : I → Type*) where
  site : ∀ i, Site (A i) (P i) (O i) U (R i)
  rank : I → ℕ
  branch : W → ∀ i, A i
  chain : W → ∀ i, P i → List U
  record : W → Z
  expand : ∀ x y, branch x = branch y → chain x = chain y → x = y
  compose : ∀ x y, chain x = chain y →
    (∀ i, (site i).view (branch x i) = (site i).view (branch y i)) → record x = record y
  restrict : ∀ x y, record x = record y → ∀ i, (∀ j, rank j < rank i →
    chain x j = chain y j ∧ (site j).single (branch x j) = (site j).single (branch y j)) →
      Nonempty (Context (site i) (branch x i) (branch y i) (chain x i) (chain y i))

variable {W I Z : Type*} {B D E F : I → Type*}

/-- Each legal change of a single branching component can be made while
fixing every other component and all unary chains. -/
def independence (t : Assembly W I U Z B D E F) (allowed : ∀ i, B i → Prop) : Prop :=
  (∀ x i, allowed i (t.branch x i)) ∧
    ∀ i a b, allowed i a → allowed i b →
      ∃ x y, t.branch x i = a ∧ t.branch y i = b ∧ t.chain x = t.chain y ∧
        ∀ j, j ≠ i → t.branch x j = t.branch y j

end GallCoverageDraft
