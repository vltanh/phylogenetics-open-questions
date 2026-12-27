module
public import Mathlib

@[expose] public section

noncomputable section
open scoped Classical
namespace CharacterObstructions
open Finset
variable {α : Type*} [DecidableEq α]
abbrev Char (α : Type*) := Finset (Finset α)
abbrev Profile (α : Type*) := Finset (Char α)
def isChar (X : Finset α) (c : Char α) : Prop :=
  c.biUnion id = X ∧ (∀ A ∈ c, A.Nonempty) ∧
    ∀ A ∈ c, ∀ B ∈ c, A ≠ B → Disjoint A B
def split (X A : Finset α) : Char α := {A,X \ A}
def binaryOK (a b : Char α) : Prop := ∃ A ∈ a, ∃ B ∈ b, Disjoint A B
/-- Full edge-split representation of an unresolved tree. -/
def isTree (X : Finset α) (T : Profile α) : Prop :=
  (∀ c ∈ T, isChar X c ∧ c.card = 2) ∧ (∀ x ∈ X, split X {x} ∈ T) ∧
  ∀ a ∈ T, ∀ b ∈ T, a ≠ b → binaryOK a b
def separates (b : Char α) (A B : Finset α) : Prop :=
  ∃ U ∈ b, ∃ V ∈ b, U ≠ V ∧ A ⊆ U ∧ B ⊆ V
def displays (T : Profile α) (c : Char α) : Prop :=
  ∀ A ∈ c, ∀ B ∈ c, A ≠ B → ∃ b ∈ T, separates b A B
def compatible (X : Finset α) (C : Profile α) : Prop :=
  ∃ T : Profile α, isTree X T ∧ ∀ c ∈ C, displays T c
def factors (X : Finset α) (c : Char α) : Profile α :=
  ((c.powerset.filter fun I => I.Nonempty ∧ I ≠ c).image fun I => split X (I.biUnion id))
/-- An edge-factor resolution of a character is a separating collection of s-1
mutually compatible bipartitions of its s state names, lifted to the taxa. -/
def resolution (X : Finset α) (c : Char α) (E : Profile α) : Prop :=
  E ⊆ factors X c ∧ E.card + 1 = c.card ∧
  (∀ a ∈ E, ∀ b ∈ E, a ≠ b → binaryOK a b) ∧
  ∀ A ∈ c, ∀ B ∈ c, A ≠ B → ∃ b ∈ E, separates b A B
def low (C : Profile α) : Profile α := C.filter fun c => c.card ≤ 3
def high (C : Profile α) : Profile α := C \ low C
def valid (X : Finset α) (C : Profile α) : Prop := ∀ c ∈ C, isChar X c
def minimalBad (X : Finset α) (C : Profile α) : Prop :=
  ¬compatible X C ∧ ∀ c ∈ C, compatible X (C.erase c)
abbrev Taxon := ℕ × Bool
def taxa (n : ℕ) : Finset Taxon :=
  (Icc 1 n).product (univ : Finset Bool)
def leaf (j : ℕ) (b : Bool) : Finset Taxon := {(j,b)}
def cherry (j : ℕ) (b : Bool) : Finset Taxon := {(j,b),(j+1,b)}
/-- Boolean false denotes a, true denotes b. -/
def endpointBlocks (n : ℕ) (modeB : Bool) : List (Finset Taxon) :=
  [leaf 1 modeB] ++ ((List.range (n-1)).map fun z =>
    cherry (z+1) (if modeB then decide ((z+1)%2 = 0) else decide ((z+1)%2 = 1))) ++
    [leaf n modeB]
def spliceBlocks (n i : ℕ) : List (Finset Taxon) :=
  [leaf 1 false] ++ ((List.range (n-1)).flatMap fun z =>
    let j := z+1
    if j = i then [leaf i (decide (i%2=1)),leaf (i+1) (decide (i%2=0))]
    else [cherry j (if j < i then decide (j%2=1) else decide (j%2=0))]) ++ [leaf n true]
def spine (X : Finset Taxon) (blocks : List (Finset Taxon)) : Profile Taxon :=
  let sides := X.image (fun x => ({x} : Finset Taxon)) ∪ blocks.toFinset ∪
    ((range (blocks.length+1)).image fun k => (blocks.take k).toFinset.biUnion id)
  (sides.filter fun A => A.Nonempty ∧ A ≠ X).image (split X)
def rejectsSplice (n i : ℕ) (c : Char Taxon) : Prop :=
  isChar (taxa n) c ∧ displays (spine (taxa n) (endpointBlocks n false)) c ∧
  displays (spine (taxa n) (endpointBlocks n true)) c ∧
  ¬displays (spine (taxa n) (spliceBlocks n i)) c
/-- The published three-state obstruction theorem in the split representation. -/
def ThreeStateObstructions (X : Finset α) : Prop :=
  ∀ C : Profile α, valid X C → (∀ c ∈ C, c.card ≤ 3) → ¬ compatible X C →
    ∃ D ⊆ C, D.card ≤ 3 ∧ ¬ compatible X D

/-- Extension from pairwise compatibility for one character and binary splits. -/
def OneCharacterExtension (X : Finset α) : Prop :=
  ∀ (B : Profile α) (c : Char α), (∀ b ∈ B, isChar X b ∧ b.card = 2) →
    isChar X c → (∀ u ∈ insert c B, ∀ v ∈ insert c B, compatible X {u,v}) →
    compatible X (insert c B)

/-- State-tree factorization for each displayed character. -/
def StateTreeFactorization (X : Finset α) : Prop :=
  ∀ (T : Profile α) (c : Char α), isTree X T → isChar X c →
    displays T c → ∃ E ⊆ T, resolution X c E

end CharacterObstructions

namespace CharacterObstructionsChallenge
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]
open CharacterObstructions

theorem factor_count (X : Finset α) (c : Char α) (hc : isChar X c) (h : c.Nonempty) :
    (factors X c).card = 2^(c.card-1)-1 := by
  sorry

theorem safe_factors_of (X : Finset α)
    (three : ThreeStateObstructions X) (extend : OneCharacterExtension X)
    (L E : Profile α) (v : valid X L) (lo : ∀ c ∈ L, c.card ≤ 3)
    (base : compatible X L) (bi : ∀ b ∈ E, isChar X b ∧ b.card = 2) :
    compatible X (L ∪ E) ↔
      (∀ b ∈ E, compatible X (insert b L)) ∧
      (∀ u ∈ E, ∀ w ∈ E, u ≠ w → binaryOK u w) := by
  sorry

theorem preserve_factor_profiles (X : Finset α) (three : ThreeStateObstructions X)
    (extend : OneCharacterExtension X) (L F : Profile α) (v : valid X L)
    (lo : ∀ c ∈ L, c.card ≤ 3) (base : compatible X L)
    (binary : ∀ b ∈ F, isChar X b ∧ b.card = 2) :
    ∃ K ⊆ L, K.card ≤ 2 * F.card ∧
      ∀ E ⊆ F, compatible X (K ∪ E) ↔ compatible X (L ∪ E) := by
  sorry

theorem compress_of (X : Finset α) (three : ThreeStateObstructions X)
    (extend : OneCharacterExtension X) (factorize : StateTreeFactorization X)
    (C : Profile α) (vc : valid X C) (base : compatible X (low C)) :
    ∃ K ⊆ low C, K.card ≤ 2 * ((high C).biUnion (factors X)).card ∧
      ∀ J ⊆ high C, compatible X (K ∪ J) ↔ compatible X (low C ∪ J) := by
  sorry

theorem linear_obstruction_of (X : Finset α) (size : 2 ≤ X.card)
    (three : ThreeStateObstructions X) (extend : OneCharacterExtension X)
    (factorize : StateTreeFactorization X)
    (C : Profile α) (vc : valid X C) (r : ℕ) (hr : 3 ≤ r)
    (arity : ∀ c ∈ C, c.card ≤ r) (bad : minimalBad X C) :
    C.card ≤ max 3 ((2^r - 1) * (high C).card) := by
  sorry

theorem splice_witness_eight :
    ∃ c : Char Taxon, c.card = 8 ∧ rejectsSplice 8 4 c := by
  sorry

end CharacterObstructionsChallenge
