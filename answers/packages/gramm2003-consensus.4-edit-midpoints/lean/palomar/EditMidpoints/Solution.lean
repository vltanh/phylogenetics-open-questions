module

public import EditMidpoints.Results

/-! Draft wrappers for the six Challenge targets. -/
public section

namespace EditMidpointsChallenge

open EditMidpoints

variable {α : Type*} [DecidableEq α]

/-- The bounded alignment feasibility test uses the minimum unit edit distance. -/
theorem editDistance_le_iff (x y : List α) (d : ℕ) :
    editDistance x y ≤ d ↔ ∃ A : List (Column α), Aligns A x y ∧ cost A ≤ d := by
  exact EditMidpoints.editDistance_le_iff x y d

/-- Theorem 1. The common words of a tight pair are precisely its specified blends. -/
theorem tight_blend (x y z : List α) (r s : ℕ) (htight : editDistance x y = r + s) :
    editDistance x z ≤ r ∧ editDistance z y ≤ s ↔
      ∃ (A : List (Column α)) (choices : List Bool),
        Aligns A x y ∧ cost A = r + s ∧ choices.length = A.length ∧
          secondCost A choices = r ∧ blend A choices = z := by
  exact EditMidpoints.tight_blend x y z r s htight

/-- Theorem 2. Distance to a blend is bounded by the unused cost of its alignment. -/
theorem slack_blend (x y z : List α) (r s : ℕ)
    (hx : editDistance x z ≤ r) (hy : editDistance z y ≤ s) :
    ∃ (A : List (Column α)) (choices : List Bool),
      Aligns A x y ∧ cost A ≤ r + s ∧ choices.length = A.length ∧
        editDistance (blend A choices) z ≤ r + s - cost A ∧
          r + s - cost A ≤ r + s - editDistance x y := by
  exact EditMidpoints.slack_blend x y z r s hx hy

/-- Corollary 3. Filtering the blends of a tight pair keeps exactly all feasible centers. -/
theorem tight_search_complete (words : List (List α)) (x y z : List α) (d : ℕ)
    (hx : x ∈ words) (hy : y ∈ words) (htight : editDistance x y = d + d) :
    IsCenter words d z ↔
      TightCandidate x y d z ∧ ∀ u ∈ words, u ≠ x → u ≠ y → editDistance z u ≤ d := by
  exact EditMidpoints.tight_search_complete words x y z d hx hy htight

/-- Theorem 4. The binary pair admits one distinct midpoint per size-d index set. -/
theorem binary_midpoints (n d : ℕ) (hd : d ≤ n) :
    editDistance (alternating false true n) (alternating false true (n - d)) = 2 * d ∧
      Function.Injective (fun S : Finset (Fin n) => markedWord false true n S) ∧
      ∀ S : Finset (Fin n), S.card = d →
        editDistance (alternating false true n) (markedWord false true n S) = d ∧
          editDistance (markedWord false true n S) (alternating false true (n - d)) = d := by
  exact EditMidpoints.binary_midpoints n d hd

/-- Theorem 5. A separator gives equal-length endpoints, with independent choices on two sides. -/
theorem equal_length_midpoints (n e m : ℕ) (he : e ≤ n) (hm : 4 * e + 1 ≤ m) :
    (equalLengthLeft n e m).length = (equalLengthRight n e m).length ∧
      editDistance (equalLengthLeft n e m) (equalLengthRight n e m) = 4 * e ∧
      Function.Injective
        (fun ST : Finset (Fin n) × Finset (Fin n) => equalLengthMarked n m ST.1 ST.2) ∧
      ∀ S T : Finset (Fin n), S.card = e → T.card = e →
        editDistance (equalLengthLeft n e m) (equalLengthMarked n m S T) = 2 * e ∧
          editDistance (equalLengthMarked n m S T) (equalLengthRight n e m) = 2 * e := by
  exact EditMidpoints.equal_length_midpoints n e m he hm

end EditMidpointsChallenge
