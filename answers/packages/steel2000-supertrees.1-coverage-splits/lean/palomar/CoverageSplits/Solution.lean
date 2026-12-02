import Mathlib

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

/-- The selected witnessed cuts form exactly one tree in its split representation. -/
theorem supertree_valid (P : List (Source α)) (hne : P ≠ [])
    (hvalid : ∀ T ∈ P, T.Valid) :
    (supertree P).Valid ∧ (supertree P).leaves = LeafUnion P ∧
      ∀ A, A ∈ (supertree P).cuts ↔ Selected P A := by
  sorry

theorem source_order_invariant {P Q : List (Source α)} (h : P.Perm Q) :
    supertree P = supertree Q := by
  sorry

theorem taxon_equivariant (e : α ≃ β) (P : List (Source α)) :
    supertree (P.map (Source.rename e)) = (supertree P).rename e := by
  sorry

theorem strict_consensus_on_common_leaves (P : List (Source α)) (hne : P ≠ [])
    (hvalid : ∀ T ∈ P, T.Valid) (hcover : CompleteCoverage P) (A : Finset α) :
    A ∈ (supertree P).cuts ↔ ∀ T ∈ P, A ∈ T.cuts := by
  sorry

abbrev PatchTaxon (r m : ℕ) := Fin r ⊕ (Fin m × Bool)

noncomputable def chainSource (r m : ℕ) (i : Fin m) : Source (PatchTaxon r m) := by
  classical
  let X := Finset.univ.filter fun taxon =>
    match taxon with
    | .inl _ => True
    | .inr (j, _) => i = j
  let sharedPrefixes := ((Finset.range (r + 1)).filter fun k => 2 ≤ k).image
    fun k => X.filter fun taxon =>
      match taxon with
      | .inl a => a.val < k
      | .inr _ => False
  exact ⟨X, sharedPrefixes ∪ sharedPrefixes.image (fun A => X \ A)⟩

/-- Rooted caterpillar specialization of the incomplete-coverage family. -/
theorem large_patchy_family (r m : ℕ) (hr : 2 ≤ r) (hm : 2 ≤ m) :
    let P := (List.finRange m).map (chainSource r m)
    (∀ T ∈ P, T.Valid ∧ T.leaves.card = r + 2 ∧ T.leaves ≠ LeafUnion P) ∧
      (supertree P).leaves.card = r + 2 * m ∧
      (supertree P).cuts.card = 2 * (r + m - 1) := by
  sorry

end CoverageSplits
