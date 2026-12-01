module
public import CharacterObstructions.Defs
public section
noncomputable section
open scoped Classical
namespace CharacterObstructions
open Finset
variable {α : Type*} [DecidableEq α]

theorem factor_resolution (X : Finset α) (size : 2 ≤ X.card) (T : Profile α) (tree : isTree X T)
    (c : Char α) (hc : isChar X c) : displays T c ↔ ∃ E ⊆ T, resolution X c E := by
  sorry

theorem one_multistate (X : Finset α) (size : 2 ≤ X.card) (B : Profile α)
    (binary : ∀ b ∈ B, isChar X b ∧ b.card = 2) (c : Char α) (hc : isChar X c)
    (pairs : ∀ u ∈ insert c B, ∀ v ∈ insert c B, compatible X {u,v}) :
    compatible X (insert c B) := by
  sorry

theorem safe_factors (X : Finset α) (size : 2 ≤ X.card) (L E : Profile α)
    (v : valid X L) (lo : ∀ c ∈ L, c.card ≤ 3) (base : compatible X L)
    (bi : ∀ b ∈ E, isChar X b ∧ b.card = 2) : compatible X (L ∪ E) ↔
      (∀ b ∈ E, compatible X (insert b L)) ∧
      (∀ u ∈ E, ∀ v ∈ E, u ≠ v → binaryOK u v) := by
  sorry

theorem factor_count (X : Finset α) (c : Char α) (hc : isChar X c) (h : c.Nonempty) :
    (factors X c).card = 2^(c.card-1)-1 := by
  sorry

theorem compress (X : Finset α) (size : 2 ≤ X.card) (C : Profile α) (vc : valid X C)
    (base : compatible X (low C)) :
    ∃ K ⊆ low C, K.card ≤ 2*((high C).biUnion (factors X)).card ∧
      ∀ J ⊆ high C, compatible X (K ∪ J) ↔ compatible X (low C ∪ J) := by
  sorry

theorem linear_obstruction (X : Finset α) (size : 2 ≤ X.card) (C : Profile α)
    (vc : valid X C) (r : ℕ) (hr : 3 ≤ r) (arity : ∀ c ∈ C, c.card ≤ r)
    (bad : minimalBad X C) : C.card ≤ max 3 ((2^r-1)*(high C).card) := by
  sorry

theorem forced_quartet (n i : ℕ) (en : 2 ∣ n) (lo : 4 ≤ i) (hi : i+4 ≤ n)
    (c : Char Taxon) (bad : rejectsSplice n i c) :
    ∃ P ∈ c, ∃ Q ∈ c, P ≠ Q ∧ cherry i false ⊆ P ∧ cherry i true ⊆ Q := by
  sorry

theorem eight_necessary (n i : ℕ) (en : 2 ∣ n) (lo : 4 ≤ i) (hi : i+4 ≤ n)
    (c : Char Taxon) (bad : rejectsSplice n i c) : 8 ≤ c.card := by
  sorry

theorem eight_attained (n i : ℕ) (en : 2 ∣ n) (lo : 4 ≤ i) (hi : i+4 ≤ n) :
    ∃ c : Char Taxon, c.card = 8 ∧ rejectsSplice n i c := by
  sorry

end CharacterObstructions
