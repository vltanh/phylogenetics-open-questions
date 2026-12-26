import MissingSeparators.Separators
import MissingSeparators.Completion

namespace MissingSeparators

/-- A simultaneous low-missingness, compatible, exponential-output family.
The strict density inequalities imply less than `1/(p+1)` missing in every
individual row and every individual column. -/
theorem dense_compatible_obstruction (q p : ℕ) (hq : 0 < q) :
    Function.Injective (matrix q (3 * p * q)) ∧
    (∀ c : Character q (3 * p * q), ∀ b : Bool,
      ∃ x, matrix q (3 * p * q) x c = some b) ∧
    Completes (matrix q (3 * p * q)) (completed q (3 * p * q)) ∧
    TreeRealizes q (3 * p * q) ∧
    (choiceFamily q (3 * p * q)).card = 2 ^ q ∧
    (∀ S : Finset (Vertex q (3 * p * q)),
      MinimalST q (3 * p * q) S ↔ S ∈ choiceFamily q (3 * p * q)) ∧
    (∀ S : Finset (Vertex q (3 * p * q)), MinimalST q (3 * p * q) S →
      Legal S ∧ S.card = 3 * p * q + q ∧
        S.card < Fintype.card (Character q (3 * p * q))) ∧
    (∀ x : Taxon q (3 * p * q),
      (p + 1) * (missingRow q (3 * p * q) x).card <
        Fintype.card (Character q (3 * p * q))) ∧
    (∀ c : Character q (3 * p * q),
      (p + 1) * (missingColumn q (3 * p * q) c).card <
        Fintype.card (Taxon q (3 * p * q))) := by
  exact ⟨matrix_rows_distinct _ _, all_states_observed hq, completed_completes _ _,
    tree_realizes hq _, choice_family_card _ _, minimal_iff_mem_family hq,
    minimal_is_legal_and_size hq, dense_rows q p, dense_columns q p⟩

end MissingSeparators
