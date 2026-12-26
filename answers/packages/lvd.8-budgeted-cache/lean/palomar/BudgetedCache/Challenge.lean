module

public import BudgetedCache.Model

namespace BudgetedCache

public section

open Finset
open scoped BigOperators

theorem overwrite_interval_is_shorter
    (prior overwrite next time : ℕ) (ordered : prior ≤ overwrite)
    (active : Alive ⟨overwrite, next, 0⟩ time) :
    Alive ⟨prior, next, 0⟩ time := by
  sorry

theorem free_boundary_slot (before after : Span)
    (abuts : before.stop = after.start) :
    ¬ ∃ t, Alive before t ∧ Alive after t := by
  sorry

theorem capacity_to_retain_all {Item : Type*} [DecidableEq Item]
    (interval : Item → Span) (all : Finset Item) (last : ℕ)
    (bounded : ∀ i ∈ all, (interval i).stop ≤ last) (capacity : ℕ) :
    Fits interval all capacity ↔
      (range (last + 1)).sup (Occupancy interval all) ≤ capacity := by
  sorry

theorem maximum_saving_minimizes_work {Item : Type*}
    (interval : Item → Span) (first second : Finset Item) (baseline : ℕ)
    (more : Saved interval second ≤ Saved interval first) :
    Work baseline interval first ≤ Work baseline interval second := by
  sorry

theorem repeated_projection_gives_same_table {Pattern Projection Table : Type*}
    (restrict : Pattern → Projection) (compute : Projection → Table)
    (first later : Pattern) (same : restrict first = restrict later) :
    compute (restrict first) = compute (restrict later) := by
  sorry

theorem grid_transition_forces_changes {Taxon : Type*} [Fintype Taxon]
    (keys : Set (Taxon → Bool)) (distance : ℕ)
    (separated : ∀ f ∈ keys, ∀ g ∈ keys, f ≠ g → distance ≤ Hamming f g)
    (a b : (Taxon → Bool) × (Taxon → Bool))
    (a_mem : a.1 ∈ keys ∧ a.2 ∈ keys) (b_mem : b.1 ∈ keys ∧ b.2 ∈ keys)
    (different : a ≠ b) :
    distance ≤ GridDistance a b := by
  sorry

theorem active_exemption_costs_at_most_one {Key Pair : Type*} [DecidableEq Key]
    (projection : Pair → Key) (order : List Pair) (time : ℕ) :
    (liveAfter projection order time).card ≤ (archivedAfter projection order time).card + 1 := by
  sorry

theorem grid_first_evaluation_work (d : ℕ) (_positive : 1 ≤ d) :
    2 * d * (2 * d - 1) + d ^ 2 ≤ 5 * d ^ 2 := by
  sorry

end

end BudgetedCache
