module

public import ReachableNJ.Defs

@[expose] public section

namespace ReachableNJ
open scoped BigOperators

variable {α β : Type*}

theorem pull_pull (e : α ≃ β) (D : Matrix β) : pull e.symm (pull e D) = D := by
  ext i j
  simp [pull]

theorem hollow_pull (e : α ≃ β) (D : Matrix β) (h : HollowSymmetric D) :
    HollowSymmetric (pull e D) := by
  exact ⟨fun i => h.1 (e i), fun i j => h.2 (e i) (e j)⟩

theorem bounded_pull (e : α ≃ β) (D : Matrix β) (B : ℚ) (h : Bounded D B) :
    Bounded (pull e D) B := by
  exact fun i j => h (e i) (e j)

theorem row_pendant [Fintype α] [DecidableEq α] (D : Matrix α) (a : α → ℚ) (i : α) :
    row (pendant D a) i = row D i + ((Fintype.card α : ℚ) - 2) * a i + ∑ j, a j := by
  simp only [row, pendant, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

theorem qScore_pendant [Fintype α] [DecidableEq α]
    (D : Matrix α) (a : α → ℚ) {i j : α} (hij : i ≠ j) :
    qScore (pendant D a) i j = qScore D i j - 2 * ∑ k, a k := by
  rw [qScore, row_pendant, row_pendant]
  simp only [pendant, ite_eq_right hij]
  dsimp [qScore]
  ring

theorem pull_pendant [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (D : Matrix β) (a : β → ℚ) :
    pull e (pendant D a) = pendant (pull e D) (a ∘ e) := by
  ext i j
  by_cases h : i = j
  · subst j; simp [pull, pendant]
  · have he : e i ≠ e j := fun h' => h (e.injective h')
    simp [pull, pendant, h, he]

theorem hollow_pendant [DecidableEq α] (D : Matrix α) (a : α → ℚ)
    (h : HollowSymmetric D) : HollowSymmetric (pendant D a) := by
  constructor
  · intro i; simp [pendant, h.1]; ring
  · intro i j
    by_cases hij : i = j
    · subst j; rfl
    · simp only [pendant, ite_eq_right hij, ite_eq_right (Ne.symm hij)]
      rw [h.2 i j]; ring

theorem forces_pendant_iff [Fintype α] [DecidableEq α]
    (D : Matrix (Sum Bool α)) (a : Sum Bool α → ℚ) :
    Forces (pendant D a) ↔ Forces D := by
  unfold Forces
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      specialize h₁ i
      rw [qScore_pendant D a (show Sum.inl false ≠ (Sum.inl true : Sum Bool α) by simp), qScore_pendant D a (show Sum.inl false ≠ (Sum.inr i : Sum Bool α) by simp)] at h₁
      linarith
    · intro i
      specialize h₂ i
      rw [qScore_pendant D a (show Sum.inl false ≠ (Sum.inl true : Sum Bool α) by simp), qScore_pendant D a (show Sum.inl true ≠ (Sum.inr i : Sum Bool α) by simp)] at h₂
      linarith
    · intro i j hij
      specialize h₃ i j hij
      rw [qScore_pendant D a (show Sum.inl false ≠ (Sum.inl true : Sum Bool α) by simp), qScore_pendant D a (show Sum.inr i ≠ (Sum.inr j : Sum Bool α) by simpa using hij)] at h₃
      linarith
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [qScore_pendant D a (show Sum.inl false ≠ (Sum.inl true : Sum Bool α) by simp), qScore_pendant D a (show Sum.inl false ≠ (Sum.inr i : Sum Bool α) by simp)]
      exact sub_lt_sub_right (h₁ i) _
    · intro i
      rw [qScore_pendant D a (show Sum.inl false ≠ (Sum.inl true : Sum Bool α) by simp), qScore_pendant D a (show Sum.inl true ≠ (Sum.inr i : Sum Bool α) by simp)]
      exact sub_lt_sub_right (h₂ i) _
    · intro i j hij
      rw [qScore_pendant D a (show Sum.inl false ≠ (Sum.inl true : Sum Bool α) by simp), qScore_pendant D a (show Sum.inr i ≠ (Sum.inr j : Sum Bool α) by simpa using hij)]
      exact sub_lt_sub_right (h₃ i j hij) _

theorem reduce_pendant [DecidableEq α] (D : Matrix (Sum Bool α))
    (a : Sum Bool α → ℚ) :
    reduce (pendant D a) = pendant (reduce D) (fun x =>
      match x with | none => 0 | some i => a (.inr i)) := by
  ext i j
  cases i <;> cases j
  · simp [reduce, pendant]
  · simp [reduce, pendant]; ring
  · simp [reduce, pendant]; ring
  · rename_i i j
    by_cases hij : i = j
    · subst j; simp [reduce, pendant]
    · simp [reduce, pendant, hij]

theorem reduce_expand [DecidableEq α] (E : Matrix (Option α)) (M : ℚ)
    (h : HollowSymmetric E) :
    reduce (expand E M) = pendant E (fun x =>
      match x with | none => M / 2 | some _ => 0) := by
  ext i j
  cases i <;> cases j
  · simp [reduce, pendant, h.1]; ring
  · simp [reduce, expand, pendant]; ring
  · simp [reduce, expand, pendant]; ring
  · rename_i i j
    by_cases hij : i = j
    · subst j; simp [reduce, expand, pendant]
    · simp [reduce, expand, pendant, hij]

theorem hollow_expand (E : Matrix (Option α)) (M : ℚ) (h : HollowSymmetric E) :
    HollowSymmetric (expand E M) := by
  constructor
  · intro i; cases i <;> simp [expand, h.1]
  · intro i j
    cases i <;> cases j
    · rename_i b c
      by_cases hbc : b = c
      · subst c; rfl
      · simp [expand, hbc, Ne.symm hbc]
    · exact h.2 _ _
    · exact h.2 _ _
    · exact h.2 _ _

theorem bounded_expand (E : Matrix (Option α)) (B M : ℚ)
    (hB : 0 ≤ B) (hM : B ≤ M) (h : Bounded E B) : Bounded (expand E M) M := by
  have hM0 : 0 ≤ M := le_trans hB hM
  intro i j
  cases i <;> cases j
  · rename_i b c
    by_cases hbc : b = c <;> simp [expand, hbc] <;> linarith
  · rename_i b j
    have he := h none (some j)
    change -M ≤ E none (some j) ∧ E none (some j) ≤ M
    constructor <;> linarith
  · rename_i i b
    have he := h (some i) none
    change -M ≤ E (some i) none ∧ E (some i) none ≤ M
    constructor <;> linarith
  · rename_i i j
    have he := h (some i) (some j)
    change -M ≤ E (some i) (some j) ∧ E (some i) (some j) ≤ M
    constructor <;> linarith

theorem metricize [DecidableEq α] (D : Matrix α) (B : ℚ)
    (hB : 0 ≤ B) (hD : HollowSymmetric D) (h : Bounded D B) :
    StrictMetric (pendant D (fun _ => (3 * B + 1) / 2)) := by
  refine ⟨hollow_pendant D _ hD, ?_, ?_⟩
  · intro i j hij
    have hijB := h i j
    simp only [pendant, ite_eq_right hij]
    linarith
  · intro i j k hij hik hjk
    have hijB := h i j
    have hikB := h i k
    have hkjB := h k j
    simp only [pendant, ite_eq_right hij, ite_eq_right hik, ite_eq_right (Ne.symm hjk)]
    linarith

end ReachableNJ
