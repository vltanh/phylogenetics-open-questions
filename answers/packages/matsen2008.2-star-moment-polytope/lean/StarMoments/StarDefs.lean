module

public import StarMoments.FaceDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

abbrev Subsets (n : ℕ) := Finset (Fin n)
abbrev Profile (n : ℕ) := Subsets n → ℝ

variable {n : ℕ}

def contains (S A : Subsets n) : ℝ := if A ⊆ S then 1 else 0
def phase (S : Subsets n) : ℝ := (-1) ^ S.card
def column (A S : Subsets n) := phase S * phase A * contains A S

def upper (w : Profile n) (A : Subsets n) := ∑ S, w S * contains S A
def inverse (q : Profile n) (S : Subsets n) := ∑ A, q A * column A S

def oddList (n : ℕ) :=
  ((Finset.univ : Finset (Subsets n)).filter (fun A => ¬ Even A.card)).toList

def fullRows (n : ℕ) := rows ((oddList n).map column)

def normalized (q : Profile n) : Prop := q ∅ = 1 ∧ ∀ A, ¬ Even A.card → q A = 0

def score (p q : Profile n) := ∑ A, q A * pair p (column A)

def endpointSum (w : Profile n) (A : Subsets n) :=
  ∑ S, w S * endpointProfile S A

def fullHalfspaces (q : Profile n) : Prop :=
  normalized q ∧ ∀ p ∈ fullRows n, 0 ≤ score p q

def normal (p : Profile n) (A : Subsets n) := pair p (column A)
def values (c : Profile n) (S : Subsets n) := pair c (endpointProfile S)

def properTest (c : Profile n) : Prop :=
  (∀ S, 0 ≤ values c S) ∧ ∃ S, 0 < values c S

/-- Maximal proper equality sets among supporting inequalities on the endpoint hull. -/
def facet (c : Profile n) : Prop :=
  properTest c ∧ ∀ d, properTest d →
    (∀ S, values c S = 0 → values d S = 0) →
      ∀ S, values d S = 0 → values c S = 0

end StarMoments
