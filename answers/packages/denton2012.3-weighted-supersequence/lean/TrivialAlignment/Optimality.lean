import TrivialAlignment.Optimization
import TrivialAlignment.Saturation

noncomputable section
open scoped BigOperators List Classical

namespace TrivialAlignment

theorem forestLikelihoodFrom_indexed {n : ℕ} {α κ H : Type*}
    [Fintype α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (weight : ℕ → H → ℝ)
    (component : ℕ → H → Fin (n + 1) → κ) (start : ℕ)
    (A : Alignment n α) :
    forestLikelihoodFrom π weight component start A =
      ((indexedColumns start A).map (fun jc =>
        forestMixture π (weight jc.1) (component jc.1) jc.2)).prod := by
  induction A generalizing start with
  | nil => simp [forestLikelihoodFrom, indexedColumns]
  | cons c A ih =>
      simp only [forestLikelihoodFrom, indexedColumns, List.map_cons, List.prod_cons]
      rw [ih]

theorem indexed_bound_product {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (π : α → ℝ) (start : ℕ)
    (A : Alignment n α) :
    ((indexedColumns start A).map (fun jc => columnBound π jc.2)).prod =
      wordWeight π (expand A) := by
  induction A generalizing start with
  | nil => simp [indexedColumns, wordWeight, expand]
  | cons c A ih =>
      change columnBound π c *
        ((indexedColumns (start + 1) A).map (fun jc => columnBound π jc.2)).prod =
          wordWeight π (columnLetters c ++ expand A)
      rw [ih, wordWeight_append, wordWeight_columnLetters]

theorem columnBound_pos {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α]
    (π : α → ℝ) (hπ : ∀ a, 0 < π a) (c : Column n α) :
    0 < columnBound π c := by
  exact Finset.prod_pos (fun a _ => hπ a)

/-- Complete optimizer characterization for actual site-indexed mixture laws. -/
theorem forest_optimal_iff {n : ℕ} {α κ H : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ : ∀ a, 0 < π a) (hsum : ∑ a, π a = 1)
    (weight : ℕ → H → ℝ) (hw : ∀ j h, 0 ≤ weight j h)
    (hweight : ∀ j, ∑ h, weight j h = 1)
    (component : ℕ → H → Fin (n + 1) → κ)
    (A : Alignment n α) (input : Fin (n + 1) → List α)
    (hA : Realizes A input) (w : List α) (hbest : BestCommon π input w) :
    forestLikelihood π weight component A = wordWeight π w ↔
      wordWeight π (expand A) = wordWeight π w ∧
        ∀ jc ∈ indexedColumns 0 A,
          forestMixture π (weight jc.1) (component jc.1) jc.2 = columnBound π jc.2 := by
  have hnonneg : ∀ a, 0 ≤ π a := fun a => le_of_lt (hπ a)
  have hupper :
      ((indexedColumns 0 A).map (fun jc => columnBound π jc.2)).prod ≤
        wordWeight π w := by
    rw [indexed_bound_product]
    exact hbest.2 _ (expand_realizes_common A input hA)
  have h := list_attainment_iff (indexedColumns 0 A)
    (fun jc => forestMixture π (weight jc.1) (component jc.1) jc.2)
    (fun jc => columnBound π jc.2) (wordWeight π w)
    (fun jc _ => forestMixture_nonneg π hnonneg (weight jc.1) (hw jc.1)
      (component jc.1) jc.2)
    (fun jc _ => forestMixture_le_columnBound π hnonneg hsum (weight jc.1)
      (hw jc.1) (hweight jc.1) (component jc.1) jc.2)
    (fun jc _ => columnBound_pos π hπ jc.2) hupper
  rw [indexed_bound_product] at h
  simpa only [forestLikelihood, forestLikelihoodFrom_indexed] using h

theorem forest_optimal_certificate {n : ℕ} {α κ H : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ0 : ∀ a, 0 < π a) (hπ1 : ∀ a, π a < 1)
    (hsum : ∑ a, π a = 1)
    (weight : ℕ → H → ℝ) (hw : ∀ j h, 0 ≤ weight j h)
    (hweight : ∀ j, ∑ h, weight j h = 1)
    (component : ℕ → H → Fin (n + 1) → κ)
    (A : Alignment n α) (input : Fin (n + 1) → List α)
    (hA : Realizes A input) (w : List α) (hbest : BestCommon π input w) :
    forestLikelihood π weight component A = wordWeight π w ↔
      wordWeight π (expand A) = wordWeight π w ∧
        ∀ jc ∈ indexedColumns 0 A, ∀ h, 0 < weight jc.1 h →
          ∃ state, ColumnCompatible (component jc.1 h) jc.2 state ∧
            Set.InjOn state (observedComponents (component jc.1 h) jc.2) := by
  rw [forest_optimal_iff π hπ0 hsum weight hw hweight component A input hA w hbest]
  constructor
  · rintro ⟨hbestA, hsat⟩
    refine ⟨hbestA, ?_⟩
    intro jc hjc
    exact (forestMixture_eq_columnBound_iff π hπ0 hπ1 hsum
      (weight jc.1) (hw jc.1) (hweight jc.1) (component jc.1) jc.2).mp (hsat jc hjc)
  · rintro ⟨hbestA, hsat⟩
    refine ⟨hbestA, ?_⟩
    intro jc hjc
    exact (forestMixture_eq_columnBound_iff π hπ0 hπ1 hsum
      (weight jc.1) (hw jc.1) (hweight jc.1) (component jc.1) jc.2).mpr (hsat jc hjc)

end TrivialAlignment
