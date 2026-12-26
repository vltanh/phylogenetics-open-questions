module

public import Mathlib

@[expose] public section

namespace CoverageSplits

/-- A reduced unrooted tree in split representation. Each cut occurs in both orientations. -/
structure Source (α : Type*) where
  leaves : Finset α
  cuts : Finset (Finset α)
  deriving DecidableEq

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def Nontrivial (X A : Finset α) : Prop :=
  A ⊆ X ∧ 2 ≤ A.card ∧ 2 ≤ (X \ A).card

def Compatible (X A B : Finset α) : Prop :=
  Disjoint A B ∨ A ⊆ B ∨ B ⊆ A ∨ Disjoint (X \ A) (X \ B)

def Source.Valid (T : Source α) : Prop :=
  T.leaves.Nonempty ∧
    (∀ A ∈ T.cuts, Nontrivial T.leaves A ∧ T.leaves \ A ∈ T.cuts) ∧
    ∀ A ∈ T.cuts, ∀ B ∈ T.cuts, Compatible T.leaves A B

def LeafUnion (P : List (Source α)) : Finset α :=
  P.foldl (fun available T => available ∪ T.leaves) ∅

noncomputable def Cohort (P : List (Source α)) (c : α) : Finset α := by
  classical
  exact (LeafUnion P).filter fun x => ∀ T ∈ P, x ∈ T.leaves ↔ c ∈ T.leaves

def Informative (T : Source α) (A : Finset α) : Prop :=
  2 ≤ (A ∩ T.leaves).card ∧ 2 ≤ (T.leaves \ A).card

def Witnessed (P : List (Source α)) (A : Finset α) : Prop :=
  (∃ T ∈ P, Informative T A) ∧
  ∀ T ∈ P, Informative T A → A ∩ T.leaves ∈ T.cuts

def CompleteCoverage (P : List (Source α)) : Prop :=
  ∀ T ∈ P, T.leaves = LeafUnion P

def ClassSide (P : List (Source α)) (A : Finset α) : Prop :=
  ∃ c ∈ LeafUnion P, A ⊆ Cohort P c ∧ ∃ T ∈ P, Cohort P c ⊂ T.leaves

def Selected (P : List (Source α)) (A : Finset α) : Prop :=
  Nontrivial (LeafUnion P) A ∧ Witnessed P A ∧
    (CompleteCoverage P ∨ ClassSide P A ∨ ClassSide P (LeafUnion P \ A))

noncomputable def supertree (P : List (Source α)) : Source α := by
  classical
  exact ⟨LeafUnion P, (LeafUnion P).powerset.filter (Selected P)⟩

def Source.rename (e : α ≃ β) (T : Source α) : Source β :=
  ⟨T.leaves.map e.toEmbedding, T.cuts.image (Finset.map e.toEmbedding)⟩

abbrev PatchTaxon (r m : ℕ) := Fin r ⊕ (Fin m × Bool)

def sharedPrefix (r m k : ℕ) : Finset (PatchTaxon r m) :=
  ((Finset.univ : Finset (Fin r)).filter fun a => a.val < k).map Function.Embedding.inl

def outsidePair (r m : ℕ) (i : Fin m) : Finset (PatchTaxon r m) :=
  (Finset.univ : Finset Bool).map ⟨fun b => Sum.inr (i,b), fun _ _ h =>
    (Prod.mk.inj (Sum.inr.inj h)).2⟩

def chainLeaves (r m : ℕ) (i : Fin m) : Finset (PatchTaxon r m) :=
  sharedPrefix r m r ∪ outsidePair r m i

def chainPrefixes (r m : ℕ) : Finset (Finset (PatchTaxon r m)) :=
  (Finset.Icc 2 r).image (sharedPrefix r m)

def chainSource (r m : ℕ) (i : Fin m) : Source (PatchTaxon r m) :=
  ⟨chainLeaves r m i, chainPrefixes r m ∪ (chainPrefixes r m).image (fun A => chainLeaves r m i \ A)⟩

end CoverageSplits
