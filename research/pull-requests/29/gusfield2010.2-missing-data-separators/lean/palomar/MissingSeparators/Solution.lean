import MissingSeparators.Main

open MissingSeparators

namespace MissingSeparatorsChallenge

/-- Lemma 1: dimensions. Manually audited proof draft; not compiled. -/
theorem matrix_dimensions (q r : ℕ) :
    Fintype.card (Taxon q r) = 3 * q + r + 1 ∧
    Fintype.card (Character q r) = 2 * q + 2 + r := by
  exact ⟨card_taxa q r, card_characters q r⟩

/-- Lemma 1: distinct rows and both observed states. Manually audited proof draft; not compiled. -/
theorem distinct_rows_and_states (q r : ℕ) (hq : 0 < q) :
    Function.Injective (matrix q r) ∧
    ∀ c : Character q r, ∀ b : Bool, ∃ x, matrix q r x c = some b := by
  exact ⟨matrix_rows_distinct q r, all_states_observed hq⟩

/-- Lemma 1: all missing-entry counts. Manually audited proof draft; not compiled. -/
theorem missing_counts (q r : ℕ) :
    (∀ e : Fin q × Phase, (missingRow q r (.inl e)).card = 2 * q) ∧
    (∀ z : Fin (r + 1), missingRow q r (.inr z) = ∅) ∧
    missingTotal q r = 6 * q ^ 2 ∧
    (∀ c : Character q r, (missingColumn q r c).card ≤ 3 * q) := by
  exact ⟨missing_row_edge, missing_row_background, missing_total q r, missing_column_bound⟩

/-- Lemma 2: actual parent-tree completion. Manually audited proof draft; not compiled. -/
theorem explicit_perfect_phylogeny (q r : ℕ) (hq : 0 < q) :
    Completes (matrix q r) (completed q r) ∧ TreeRealizes q r := by
  exact ⟨completed_completes q r, tree_realizes hq r⟩

/-- Lemma 3: separation criterion. Manually audited proof draft; not compiled. -/
theorem separator_criterion (q r : ℕ) (hq : 0 < q) (S : Finset (Vertex q r)) :
    Separates q r S ↔
      coreVertex .source ∉ S ∧ coreVertex .sink ∉ S ∧
      (∀ j : Fin r, markerZero j ∈ S) ∧
      (∀ i : Fin q, coreVertex (.left i) ∈ S ∨ coreVertex (.right i) ∈ S) := by
  exact separates_iff hq S

/-- Theorem 4: exact classification. Manually audited proof draft; not compiled. -/
theorem minimal_classification (q r : ℕ) (hq : 0 < q) (S : Finset (Vertex q r)) :
    MinimalST q r S ↔ ∃ σ : Fin q → Bool, S = choiceSet σ := by
  exact minimal_iff_choice hq S

/-- Theorem 4: exact 2^q count. Manually audited proof draft; not compiled. -/
theorem exact_family_count (q r : ℕ) (hq : 0 < q) :
    (choiceFamily q r).card = 2 ^ q ∧
    ∀ S : Finset (Vertex q r), MinimalST q r S ↔ S ∈ choiceFamily q r := by
  exact ⟨choice_family_card q r, minimal_iff_mem_family hq⟩

/-- Theorem 4: legality and size below m. Manually audited proof draft; not compiled. -/
theorem legal_separator_size (q r : ℕ) (hq : 0 < q) (S : Finset (Vertex q r))
    (hS : MinimalST q r S) :
    Legal S ∧ S.card = r + q ∧ S.card < Fintype.card (Character q r) := by
  exact minimal_is_legal_and_size hq S hS

/-- Theorem 4: finite output-length lower bound. Manually audited proof draft; not compiled. -/
theorem listing_lower_bound (q r : ℕ) (hq : 0 < q) (L : List (Finset (Vertex q r)))
    (hL : ∀ S, MinimalST q r S → S ∈ L) : 2 ^ q ≤ L.length := by
  exact enumeration_output_bound hq L hL

/-- Corollary 5: density of every row and column. Manually audited proof draft; not compiled. -/
theorem dense_rows_and_columns (q p : ℕ) :
    (∀ x : Taxon q (3 * p * q),
      (p + 1) * (missingRow q (3 * p * q) x).card <
        Fintype.card (Character q (3 * p * q))) ∧
    (∀ c : Character q (3 * p * q),
      (p + 1) * (missingColumn q (3 * p * q) c).card <
        Fintype.card (Taxon q (3 * p * q))) := by
  exact ⟨dense_rows q p, dense_columns q p⟩

end MissingSeparatorsChallenge
