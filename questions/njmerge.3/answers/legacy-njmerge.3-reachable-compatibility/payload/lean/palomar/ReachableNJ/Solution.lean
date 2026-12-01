import ReachableNJ.Main

namespace ReachableNJChallenge
open ReachableNJ

section MatrixTargets
variable {α β : Type*}

theorem qScore_pendant [Fintype α] [DecidableEq α]
    (D : Matrix α) (a : α → ℚ) {i j : α} (hij : i ≠ j) :
    qScore (pendant D a) i j = qScore D i j - 2 * ∑ k, a k := by
  exact ReachableNJ.qScore_pendant D a hij

theorem reduce_pendant [DecidableEq α] (D : Matrix (Sum Bool α))
    (a : Sum Bool α → ℚ) :
    reduce (pendant D a) = pendant (reduce D) (fun x =>
      match x with | none => 0 | some i => a (.inr i)) := by
  exact ReachableNJ.reduce_pendant D a

end MatrixTargets

section ForceTargets
variable {α : Type*} [Fintype α]

theorem forces_expand (E : Matrix (Option α)) (B : ℚ)
    (hk : 3 ≤ Fintype.card α) (hB : 1 ≤ B)
    (hE : HollowSymmetric E) (hb : Bounded E B) :
    Forces (expand E (8 * ((Fintype.card α : ℚ) + 2) * B)) := by
  exact ReachableNJ.forces_expand E B hk hB hE hb

end ForceTargets

section ScheduleTargets

theorem strict_metric_realization {n : ℕ} (s : Schedule n) (hn : 4 ≤ n) :
    ∃ D : Matrix (Fin n), StrictMetric D ∧ Realizes s D ∧
      (∀ i j, i ≠ j → 2 * (amplitude s : ℚ) + 1 ≤ D i j ∧
        D i j ≤ 4 * (amplitude s : ℚ) + 1) ∧
      amplitude s ≤ (8 * n) ^ steps s ∧ steps s ≤ n - 4 := by
  exact ReachableNJ.strict_metric_realization s hn

end ScheduleTargets

section OccurrencesTargets
variable {α : Type*} [DecidableEq α]

theorem disjoint_initial_occurrences {m : ℕ} (taxon : ℕ → α) :
    Function.Injective (fun p : Fin m × Fin 4 =>
      occurrenceLabel taxon 0 (occurrence p.1 p.2)) := by
  exact ReachableNJ.disjoint_initial_occurrences taxon

theorem label_transition (taxon : ℕ → α) (p i : ℕ) :
    occurrenceLabel taxon (p + 1) i = absorb (taxon p) p (occurrenceLabel taxon p i) := by
  exact ReachableNJ.label_transition taxon p i

theorem first_step_unchanged (taxon : ℕ → α) (p : ℕ) (hp : FirstOccurrence taxon p) :
    occurrenceLabel taxon (p + 1) = occurrenceLabel taxon p := by
  exact ReachableNJ.first_step_unchanged taxon p hp

theorem nonfirst_step_labels (taxon : ℕ → α) (p : ℕ) (hp : ¬FirstOccurrence taxon p) :
    occurrenceLabel taxon p p = (taxon p, some p) ∧
      ∃ j < p, occurrenceLabel taxon p j = (taxon p, none) := by
  exact ReachableNJ.nonfirst_step_labels taxon p hp

theorem no_row_contains_both {m : ℕ} (taxon : ℕ → α) (s p : ℕ) (i : Fin m)
    (hi : Quartet.Good (sourceProfile taxon i)) :
    ¬ ((taxon p, none) ∈ Quartet.taxa (currentProfile taxon s i) ∧
      (taxon p, some p) ∈ Quartet.taxa (currentProfile taxon s i)) := by
  exact ReachableNJ.no_row_contains_both taxon s p i hi

theorem current_pair_tree {m : ℕ} (taxon : ℕ → α) (s : ℕ) (i j : Fin m)
    (hi : Quartet.Good (sourceProfile taxon i)) (hj : Quartet.Good (sourceProfile taxon j))
    (hs : Quartet.SideSeparated (sourceProfile taxon i) (sourceProfile taxon j)) :
    ∃ t : Tree (α × Option ℕ), t.WellFormed ∧
      t.leaves = Quartet.taxa (currentProfile taxon s i) ∪
        Quartet.taxa (currentProfile taxon s j) ∧
      t.Displays (currentProfile taxon s i) ∧ t.Displays (currentProfile taxon s j) := by
  exact ReachableNJ.current_pair_tree taxon s i j hi hj hs

theorem terminal_compatibility_iff {m : ℕ} (taxon : ℕ → α) :
    Compatible (currentProfile (m := m) taxon (4 * m)) ↔
      Compatible (sourceProfile (m := m) taxon) := by
  exact ReachableNJ.terminal_compatibility_iff taxon

end OccurrencesTargets

end ReachableNJChallenge
