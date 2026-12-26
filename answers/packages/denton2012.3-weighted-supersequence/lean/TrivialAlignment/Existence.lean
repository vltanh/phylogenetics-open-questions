import TrivialAlignment.Optimization

/-!
The maximum common-word weight is attained for every finite input.
The proof bounds an actual expanded alignment by the total input length,
so it does not assume existence of an optimal supersequence.
-/

noncomputable section
open scoped BigOperators List Classical

namespace TrivialAlignment

theorem columnLetters_length_le {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (c : Column n α) :
    (columnLetters c).length ≤ ∑ i, (c i).toList.length := by
  classical
  have hone : ∀ a ∈ columnSupport c,
      (1 : ℕ) ≤ ∑ i : Fin (n + 1), if c i = some a then 1 else 0 := by
    intro a ha
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp ha).2
    calc
      (1 : ℕ) = (if c i = some a then 1 else 0) := by rw [if_pos hi]
      _ ≤ ∑ j : Fin (n + 1), if c j = some a then 1 else 0 :=
        Finset.single_le_sum (f := fun j => if c j = some a then 1 else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  calc
    (columnLetters c).length = ∑ _a ∈ columnSupport c, (1 : ℕ) := by
      simp [columnLetters]
    _ ≤ ∑ a ∈ columnSupport c, ∑ i : Fin (n + 1),
        if c i = some a then 1 else 0 := Finset.sum_le_sum hone
    _ = ∑ i : Fin (n + 1), ∑ a ∈ columnSupport c,
        if c i = some a then 1 else 0 := Finset.sum_comm
    _ = ∑ i, (c i).toList.length := by
      apply Finset.sum_congr rfl
      intro i _
      cases hi : c i with
      | none => simp [hi]
      | some a =>
          have ha : a ∈ columnSupport c :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ a, i, hi⟩
          simp [hi, ha]

/-- Every distinct emitted column letter accounts for at least one actual input entry. -/
theorem expand_length_le {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Alignment n α) : (expand A).length ≤ ∑ i, (row A i).length := by
  induction A with
  | nil => simp [expand, row]
  | cons c A ih =>
      change (columnLetters c ++ expand A).length ≤ ∑ i, (row (c :: A) i).length
      simp only [List.length_append, row_cons, Finset.sum_add_distrib]
      exact Nat.add_le_add (columnLetters_length_le c) ih

/-- A possibly very long common word is dominated by one within the total input length. -/
theorem bounded_common_dominator {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a)
    (hsum : ∑ a, π a = 1) (input : Fin (n + 1) → List α)
    (w : List α) (hw : Common input w) :
    ∃ z : List α, Common input z ∧ z.length ≤ ∑ i, (input i).length ∧
      wordWeight π w ≤ wordWeight π z := by
  let A := greedyAlignment input w
  have hA : Realizes A input := greedyAlignment_realizes input w hw
  refine ⟨expand A, expand_realizes_common A input hA, ?_, ?_⟩
  · calc
      (expand A).length ≤ ∑ i, (row A i).length := expand_length_le A
      _ = ∑ i, (input i).length := by
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg List.length (hA i)
  · exact (greedyAlignment_weight π hπ input w).trans
      (zeroLikelihood_le_expand π hπ hsum A)

theorem concatenation_common {n : ℕ} {α : Type*}
    (input : Fin (n + 1) → List α) : Common input (List.ofFn input).flatten := by
  intro i
  have hi : input i ∈ List.ofFn input :=
    (List.mem_ofFn' input (input i)).mpr ⟨i, rfl⟩
  have hs := (List.singleton_sublist.mpr hi).flatten
  simpa using hs

/-- An all-input optimum theorem, with an explicit finite search length bound. -/
theorem exists_best_common {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a)
    (hsum : ∑ a, π a = 1) (input : Fin (n + 1) → List α) :
    ∃ w : List α, BestCommon π input w ∧ w.length ≤ ∑ i, (input i).length := by
  classical
  let total := ∑ i, (input i).length
  let candidates : Set (List α) := {w | Common input w ∧ w.length ≤ total}
  have hfinite : candidates.Finite :=
    (List.finite_length_le α total).subset (by
      intro w hw
      exact hw.2)
  obtain ⟨z, hz, hzlen, _⟩ := bounded_common_dominator π hπ hsum input
    (List.ofFn input).flatten (concatenation_common input)
  have hnonempty : hfinite.toFinset.Nonempty := by
    refine ⟨z, hfinite.mem_toFinset.mpr ?_⟩
    exact ⟨hz, hzlen⟩
  obtain ⟨best, hbestmem, hmax⟩ :=
    Finset.exists_max_image hfinite.toFinset (wordWeight π) hnonempty
  have hbest := hfinite.mem_toFinset.mp hbestmem
  refine ⟨best, ⟨hbest.1, ?_⟩, hbest.2⟩
  intro w hw
  obtain ⟨v, hv, hvlen, hweight⟩ := bounded_common_dominator π hπ hsum input w hw
  exact hweight.trans (hmax v (hfinite.mem_toFinset.mpr ⟨hv, hvlen⟩))

theorem exists_optimal_zero_alignment {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a)
    (hsum : ∑ a, π a = 1) (input : Fin (n + 1) → List α) :
    ∃ A : Alignment n α, Realizes A input ∧
      ∀ B : Alignment n α, Realizes B input → zeroLikelihood π B ≤ zeroLikelihood π A := by
  obtain ⟨w, hbest, _⟩ := exists_best_common π hπ hsum input
  obtain ⟨A, hA, heq⟩ := optimal_common_witness π hπ hsum input w hbest
  refine ⟨A, hA, ?_⟩
  intro B hB
  rw [heq]
  exact (zeroLikelihood_le_expand π hπ hsum B).trans
    (hbest.2 _ (expand_realizes_common B input hB))

end TrivialAlignment
