module
public import CharacterObstructions.Results
public section
namespace CharacterObstructionsChallenge
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]
open CharacterObstructions

/-- Lemma 1, state-tree binary factor equivalence. -/
theorem factor_resolution (X : Finset α) (size : 2 ≤ X.card) (T : Profile α) (tree : isTree X T)
    (c : Char α) (hc : isChar X c) : displays T c ↔ ∃ E ⊆ T, resolution X c E := by
  exact CharacterObstructions.factor_resolution X size T tree c hc

/-- Lemma 2, one multistate character with compatible binary characters. -/
theorem one_multistate (X : Finset α) (size : 2 ≤ X.card) (B : Profile α)
    (binary : ∀ b ∈ B, isChar X b ∧ b.card = 2) (c : Char α) (hc : isChar X c)
    (pairs : ∀ u ∈ insert c B, ∀ v ∈ insert c B, compatible X {u,v}) :
    compatible X (insert c B) := by
  exact CharacterObstructions.one_multistate X size B binary c hc pairs

/-- Theorem 3, individual factor safety with a compatible low-state profile. -/
theorem safe_factors (X : Finset α) (size : 2 ≤ X.card) (L E : Profile α)
    (v : valid X L) (lo : ∀ c ∈ L, c.card ≤ 3) (base : compatible X L)
    (bi : ∀ b ∈ E, isChar X b ∧ b.card = 2) : compatible X (L ∪ E) ↔
      (∀ b ∈ E, compatible X (insert b L)) ∧
      (∀ u ∈ E, ∀ v ∈ E, u ≠ v → binaryOK u v) := by
  exact CharacterObstructions.safe_factors X size L E v lo base bi

/-- Theorem 3, distinct factors of a character. -/
theorem factor_count (X : Finset α) (c : Char α) (hc : isChar X c) (h : c.Nonempty) :
    (factors X c).card = 2^(c.card-1)-1 := by
  exact CharacterObstructions.factor_count X c hc h

/-- Theorem 3, extraction preserving all high-state subfamilies. -/
theorem compress (X : Finset α) (size : 2 ≤ X.card) (C : Profile α) (vc : valid X C)
    (base : compatible X (low C)) :
    ∃ K ⊆ low C, K.card ≤ 2*((high C).biUnion (factors X)).card ∧
      ∀ J ⊆ high C, compatible X (K ∪ J) ↔ compatible X (low C ∪ J) := by
  exact CharacterObstructions.compress X size C vc base

/-- Corollary 4, linear minimal-obstruction bound. -/
theorem linear_obstruction (X : Finset α) (size : 2 ≤ X.card) (C : Profile α)
    (vc : valid X C) (r : ℕ) (hr : 3 ≤ r) (arity : ∀ c ∈ C, c.card ≤ r)
    (bad : minimalBad X C) : C.card ≤ max 3 ((2^r-1)*(high C).card) := by
  exact CharacterObstructions.linear_obstruction X size C vc r hr arity bad

/-- Theorem 5, a splice-rejecting common character forces the specified quartet. -/
theorem forced_quartet (n i : ℕ) (en : 2 ∣ n) (lo : 4 ≤ i) (hi : i+4 ≤ n)
    (c : Char Taxon) (bad : rejectsSplice n i c) :
    ∃ P ∈ c, ∃ Q ∈ c, P ≠ Q ∧ cherry i false ⊆ P ∧ cherry i true ⊆ Q := by
  exact CharacterObstructions.forced_quartet n i en lo hi c bad

/-- Theorem 5, eight states are required on the two lobster endpoints. -/
theorem eight_necessary (n i : ℕ) (en : 2 ∣ n) (lo : 4 ≤ i) (hi : i+4 ≤ n)
    (c : Char Taxon) (bad : rejectsSplice n i c) : 8 ≤ c.card := by
  exact CharacterObstructions.eight_necessary n i en lo hi c bad

/-- Theorem 5, the interior splice threshold is attained. -/
theorem eight_attained (n i : ℕ) (en : 2 ∣ n) (lo : 4 ≤ i) (hi : i+4 ≤ n) :
    ∃ c : Char Taxon, c.card = 8 ∧ rejectsSplice n i c := by
  exact CharacterObstructions.eight_attained n i en lo hi

end CharacterObstructionsChallenge
