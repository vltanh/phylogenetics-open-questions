import TrivialAlignment.AlignmentDefs

/-!
Actual list combinatorics for the weighted-supersequence reduction.
An alignment is the concrete list of option-valued columns from `Defs`.
No existence of a realizing alignment is assumed: `greedyAlignment`
constructs one from any common supersequence.
-/

noncomputable section
open scoped BigOperators List Classical

namespace TrivialAlignment

theorem wordWeight_nonneg {α : Type*} (π : α → ℝ)
    (hπ : ∀ a, 0 ≤ π a) (w : List α) : 0 ≤ wordWeight π w := by
  induction w with
  | nil => simp [wordWeight]
  | cons a w ih =>
      simpa [wordWeight] using mul_nonneg (hπ a) ih

theorem wordWeight_append {α : Type*} (π : α → ℝ) (u v : List α) :
    wordWeight π (u ++ v) = wordWeight π u * wordWeight π v := by
  simp [wordWeight, List.map_append, List.prod_append]

theorem row_cons {n : ℕ} {α : Type*} (c : Column n α)
    (A : Alignment n α) (i : Fin (n + 1)) :
    row (c :: A) i = (c i).toList ++ row A i := by
  cases h : c i <;> simp [row, h]

theorem mem_columnLetters {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (c : Column n α) (a : α) :
    a ∈ columnLetters c ↔ ∃ i, c i = some a := by
  simp [columnLetters, columnSupport]

/-- Every concrete alignment row occurs in the expanded word in its original order. -/
theorem row_sublist_expand {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Alignment n α) (i : Fin (n + 1)) : row A i <+ expand A := by
  induction A with
  | nil => simp [row, expand]
  | cons c A ih =>
      cases h : c i with
      | none =>
          have hs := (List.nil_sublist (columnLetters c)).append ih
          simpa [row, expand, h] using hs
      | some a =>
          have ha : a ∈ columnLetters c := (mem_columnLetters c a).mpr ⟨i, h⟩
          have hs := (List.singleton_sublist.mpr ha).append ih
          simpa [row, expand, h] using hs

theorem expand_realizes_common {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Alignment n α) (input : Fin (n + 1) → List α)
    (hA : Realizes A input) : Common input (expand A) := by
  intro i
  rw [← hA i]
  exact row_sublist_expand A i

theorem wordWeight_columnLetters {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (π : α → ℝ) (c : Column n α) :
    wordWeight π (columnLetters c) = columnBound π c := by
  simp [wordWeight, columnLetters, columnBound]

/-- Expansion preserves precisely the product of the distinct-letter column bounds. -/
theorem wordWeight_expand {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (π : α → ℝ) (A : Alignment n α) :
    wordWeight π (expand A) = (A.map (columnBound π)).prod := by
  induction A with
  | nil => simp [expand, wordWeight]
  | cons c A ih =>
      change wordWeight π (columnLetters c ++ expand A) =
        columnBound π c * (A.map (columnBound π)).prod
      rw [wordWeight_append, wordWeight_columnLetters, ih]

theorem consumeLetter_sublist {α : Type*} [DecidableEq α]
    (a : α) {u v : List α} (h : u <+ a :: v) :
    consumeLetter a u <+ v := by
  cases u with
  | nil => simp [consumeLetter]
  | cons b u =>
      by_cases hba : b = a
      · subst b
        simpa [consumeLetter] using (List.cons_sublist_cons.mp h)
      · simpa [consumeLetter, hba] using (List.Sublist.of_cons_of_ne hba h)

theorem afterLetter_common {n : ℕ} {α : Type*} [DecidableEq α]
    (input : Fin (n + 1) → List α) (a : α) (w : List α)
    (h : Common input (a :: w)) : Common (afterLetter input a) w := by
  intro i
  exact consumeLetter_sublist a (h i)

/-- The emitted entry and remaining suffix exactly reconstruct the previous row. -/
theorem greedyColumn_restore {n : ℕ} {α : Type*} [DecidableEq α]
    (input : Fin (n + 1) → List α) (a : α) (i : Fin (n + 1)) :
    (greedyColumn input a i).toList ++ afterLetter input a i = input i := by
  cases h : input i with
  | nil => simp [greedyColumn, afterLetter, consumeLetter, h]
  | cons b w =>
      by_cases hba : b = a <;>
        simp [greedyColumn, afterLetter, consumeLetter, h, hba]

/-- The construction respects every input row, including its order and multiplicities. -/
theorem greedyAlignment_realizes {n : ℕ} {α : Type*} [DecidableEq α]
    (input : Fin (n + 1) → List α) (w : List α) :
    Common input w → Realizes (greedyAlignment input w) input := by
  induction w generalizing input with
  | nil =>
      intro h i
      have hi : input i = [] := List.eq_nil_of_sublist_nil (h i)
      simp [greedyAlignment, row, hi]
  | cons a w ih =>
      intro h i
      have htail := ih (afterLetter input a) (afterLetter_common input a w h)
      change row (greedyColumn input a :: greedyAlignment (afterLetter input a) w) i =
        input i
      rw [row_cons, htail i]
      exact greedyColumn_restore input a i

theorem greedyColumn_compatible {n : ℕ} {α : Type*} [DecidableEq α]
    (input : Fin (n + 1) → List α) (a : α) :
    ∀ i, greedyColumn input a i = none ∨ greedyColumn input a i = some a := by
  intro i
  cases h : input i with
  | nil => exact Or.inl (by simp [greedyColumn, h])
  | cons b w =>
      by_cases hba : b = a
      · exact Or.inr (by simp [greedyColumn, h, hba])
      · exact Or.inl (by simp [greedyColumn, h, hba])

/-- The selected root letter supplies a literal summand of the zero-edge probability. -/
theorem zeroMass_ge_letter {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (c : Column n α) (a : α)
    (hc : ∀ i, c i = none ∨ c i = some a) : π a ≤ zeroMass π c := by
  unfold zeroMass
  calc
    π a = (if (∀ i, c i = none ∨ c i = some a) then π a else 0) := by
      rw [if_pos hc]
    _ ≤ ∑ b, if (∀ i, c i = none ∨ c i = some b) then π b else 0 := by
      apply Finset.single_le_sum (f := fun b => if (∀ i, c i = none ∨ c i = some b) then π b else 0)
      · intro b hb
        split_ifs
        · exact hπ b
        · exact le_rfl
      · exact Finset.mem_univ a

/-- A constructive common-word witness needs only nonnegative letter weights.
Normalization to a probability vector is imposed separately by the model theorem. -/
theorem greedyAlignment_weight {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a)
    (input : Fin (n + 1) → List α) (w : List α) :
    wordWeight π w ≤ zeroLikelihood π (greedyAlignment input w) := by
  induction w generalizing input with
  | nil => simp [wordWeight, zeroLikelihood, greedyAlignment]
  | cons a w ih =>
      change π a * wordWeight π w ≤
        zeroMass π (greedyColumn input a) *
          zeroLikelihood π (greedyAlignment (afterLetter input a) w)
      have hcol := zeroMass_ge_letter π hπ (greedyColumn input a) a
        (greedyColumn_compatible input a)
      exact mul_le_mul hcol (ih (afterLetter input a))
        (wordWeight_nonneg π hπ w) ((hπ a).trans hcol)

/-- Every weighted common supersequence yields a concrete realizing alignment
whose actual zero-edge likelihood is at least the word's weight. -/
theorem exists_alignment_of_common {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a)
    (input : Fin (n + 1) → List α) (w : List α) (hw : Common input w) :
    ∃ A : Alignment n α, Realizes A input ∧ wordWeight π w ≤ zeroLikelihood π A := by
  exact ⟨greedyAlignment input w, greedyAlignment_realizes input w hw,
    greedyAlignment_weight π hπ input w⟩

/-- An all-gap column has its actual zero-edge probability equal to one. -/
theorem zeroMass_all_gap {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (π : α → ℝ) (hπ : ∑ a, π a = 1) (c : Column n α)
    (hc : ∀ i, c i = none) : zeroMass π c = 1 := by
  simp [zeroMass, hc, hπ]

theorem row_removeGapColumns {n : ℕ} {α : Type*} [DecidableEq α]
    (A : Alignment n α) (i : Fin (n + 1)) :
    row (removeGapColumns A) i = row A i := by
  induction A with
  | nil => rfl
  | cons c A ih =>
      by_cases hc : ∃ j, c j ≠ none
      · simp only [removeGapColumns, if_pos hc, row_cons, ih]
      · have hi : c i = none := by
          by_contra h
          exact hc ⟨i, h⟩
        simp [removeGapColumns, hc, row_cons, hi, ih]

theorem realizes_removeGapColumns {n : ℕ} {α : Type*} [DecidableEq α]
    (A : Alignment n α) (input : Fin (n + 1) → List α)
    (hA : Realizes A input) : Realizes (removeGapColumns A) input := by
  intro i
  exact (row_removeGapColumns A i).trans (hA i)

theorem zeroLikelihood_removeGapColumns {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (π : α → ℝ) (hπ : ∑ a, π a = 1)
    (A : Alignment n α) :
    zeroLikelihood π (removeGapColumns A) = zeroLikelihood π A := by
  induction A with
  | nil => rfl
  | cons c A ih =>
      by_cases hc : ∃ i, c i ≠ none
      · simp only [removeGapColumns, if_pos hc]
        change zeroMass π c * zeroLikelihood π (removeGapColumns A) =
          zeroMass π c * zeroLikelihood π A
        rw [ih]
      · have hgap : ∀ i, c i = none := by
          intro i
          by_contra h
          exact hc ⟨i, h⟩
        simp only [removeGapColumns, if_neg hc]
        change zeroLikelihood π (removeGapColumns A) = zeroMass π c * zeroLikelihood π A
        rw [ih, zeroMass_all_gap π hπ c hgap, one_mul]

theorem removeGapColumns_nonempty {n : ℕ} {α : Type*} [DecidableEq α]
    (A : Alignment n α) : ∀ c ∈ removeGapColumns A, ∃ i, c i ≠ none := by
  induction A with
  | nil => simp [removeGapColumns]
  | cons c A ih =>
      by_cases hc : ∃ i, c i ≠ none
      · intro d hd
        have hd' : d ∈ c :: removeGapColumns A := by
          simpa only [removeGapColumns, if_pos hc] using hd
        rcases List.mem_cons.mp hd' with hdc | hdA
        · subst d
          exact hc
        · exact ih d hdA
      · simpa only [removeGapColumns, if_neg hc] using ih

/-- The constructive witness also satisfies the standard nonempty-column convention. -/
theorem exists_nonempty_alignment_of_common {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a)
    (hπsum : ∑ a, π a = 1) (input : Fin (n + 1) → List α)
    (w : List α) (hw : Common input w) :
    ∃ A : Alignment n α, Realizes A input ∧ (∀ c ∈ A, ∃ i, c i ≠ none) ∧
      wordWeight π w ≤ zeroLikelihood π A := by
  obtain ⟨A, hA, hweight⟩ := exists_alignment_of_common π hπ input w hw
  refine ⟨removeGapColumns A, realizes_removeGapColumns A input hA,
    removeGapColumns_nonempty A, ?_⟩
  rw [zeroLikelihood_removeGapColumns π hπsum A]
  exact hweight

end TrivialAlignment
