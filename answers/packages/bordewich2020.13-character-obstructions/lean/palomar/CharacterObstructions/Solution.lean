module
public import CharacterObstructions.Compression
public import CharacterObstructions.Splice

@[expose] public section

namespace CharacterObstructionsChallenge
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]
open CharacterObstructions

theorem factor_count (X : Finset α) (c : Char α) (hc : isChar X c) (h : c.Nonempty) :
    (factors X c).card = 2^(c.card-1)-1 := by
  exact CharacterObstructions.factor_count X c hc h

theorem safe_factors_of (X : Finset α)
    (three : ThreeStateObstructions X) (extend : OneCharacterExtension X)
    (L E : Profile α) (v : valid X L) (lo : ∀ c ∈ L, c.card ≤ 3)
    (base : compatible X L) (bi : ∀ b ∈ E, isChar X b ∧ b.card = 2) :
    compatible X (L ∪ E) ↔
      (∀ b ∈ E, compatible X (insert b L)) ∧
      (∀ u ∈ E, ∀ w ∈ E, u ≠ w → binaryOK u w) := by
  exact CharacterObstructions.safe_factors_of X three extend L E v lo base bi

theorem preserve_factor_profiles (X : Finset α) (three : ThreeStateObstructions X)
    (extend : OneCharacterExtension X) (L F : Profile α) (v : valid X L)
    (lo : ∀ c ∈ L, c.card ≤ 3) (base : compatible X L)
    (binary : ∀ b ∈ F, isChar X b ∧ b.card = 2) :
    ∃ K ⊆ L, K.card ≤ 2 * F.card ∧
      ∀ E ⊆ F, compatible X (K ∪ E) ↔ compatible X (L ∪ E) := by
  exact CharacterObstructions.preserve_factor_profiles X three extend L F v lo base binary

theorem compress_of (X : Finset α) (three : ThreeStateObstructions X)
    (extend : OneCharacterExtension X) (factorize : StateTreeFactorization X)
    (C : Profile α) (vc : valid X C) (base : compatible X (low C)) :
    ∃ K ⊆ low C, K.card ≤ 2 * ((high C).biUnion (factors X)).card ∧
      ∀ J ⊆ high C, compatible X (K ∪ J) ↔ compatible X (low C ∪ J) := by
  exact CharacterObstructions.compress_of X three extend factorize C vc base

theorem linear_obstruction_of (X : Finset α) (size : 2 ≤ X.card)
    (three : ThreeStateObstructions X) (extend : OneCharacterExtension X)
    (factorize : StateTreeFactorization X)
    (C : Profile α) (vc : valid X C) (r : ℕ) (hr : 3 ≤ r)
    (arity : ∀ c ∈ C, c.card ≤ r) (bad : minimalBad X C) :
    C.card ≤ max 3 ((2^r - 1) * (high C).card) := by
  exact CharacterObstructions.linear_obstruction_of X size three extend factorize C vc r hr arity bad

theorem splice_witness_eight :
    ∃ c : Char Taxon, c.card = 8 ∧ rejectsSplice 8 4 c := by
  exact CharacterObstructions.splice_witness_eight

end CharacterObstructionsChallenge
