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
  exact ⟨ordered.trans active.1, active.2⟩

theorem free_boundary_slot (before after : Span)
    (abuts : before.stop = after.start) :
    ¬ ∃ t, Alive before t ∧ Alive after t := by
  rintro ⟨t, hbefore, hafter⟩
  have left := hbefore.2
  have right := hafter.1
  omega

theorem capacity_to_retain_all {Item : Type*} [DecidableEq Item]
    (interval : Item → Span) (all : Finset Item) (last : ℕ)
    (bounded : ∀ i ∈ all, (interval i).stop ≤ last) (capacity : ℕ) :
    Fits interval all capacity ↔
      (range (last + 1)).sup (Occupancy interval all) ≤ capacity := by
  constructor
  · intro fits
    exact Finset.sup_le (fun time _ => fits time)
  · intro peak time
    by_cases within : time < last + 1
    · exact (Finset.le_sup (f := Occupancy interval all) (Finset.mem_range.mpr within)).trans peak
    · have empty : all.filter (fun i => Alive (interval i) time) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro i hm halive
        have hstop := bounded i hm
        have htime := halive.2
        omega
      simp [Occupancy, empty]

theorem maximum_saving_minimizes_work {Item : Type*}
    (interval : Item → Span) (first second : Finset Item) (baseline : ℕ)
    (more : Saved interval second ≤ Saved interval first) :
    Work baseline interval first ≤ Work baseline interval second := by
  exact Nat.sub_le_sub_left more baseline

theorem repeated_projection_gives_same_table {Pattern Projection Table : Type*}
    (restrict : Pattern → Projection) (compute : Projection → Table)
    (first later : Pattern) (same : restrict first = restrict later) :
    compute (restrict first) = compute (restrict later) := by
  exact congrArg compute same

theorem grid_transition_forces_changes {Taxon : Type*} [Fintype Taxon]
    (keys : Set (Taxon → Bool)) (distance : ℕ)
    (separated : ∀ f ∈ keys, ∀ g ∈ keys, f ≠ g → distance ≤ Hamming f g)
    (a b : (Taxon → Bool) × (Taxon → Bool))
    (a_mem : a.1 ∈ keys ∧ a.2 ∈ keys) (b_mem : b.1 ∈ keys ∧ b.2 ∈ keys)
    (different : a ≠ b) :
    distance ≤ GridDistance a b := by
  unfold GridDistance
  by_cases left : a.1 = b.1
  · have right : a.2 ≠ b.2 := fun h => different (Prod.ext left h)
    exact (separated a.2 a_mem.2 b.2 b_mem.2 right).trans (Nat.le_add_left _ _)
  · exact (separated a.1 a_mem.1 b.1 b_mem.1 left).trans (Nat.le_add_right _ _)

theorem active_exemption_costs_at_most_one {Key Pair : Type*} [DecidableEq Key]
    (projection : Pair → Key) (order : List Pair) (time : ℕ) :
    (liveAfter projection order time).card ≤ (archivedAfter projection order time).card + 1 := by
  unfold archivedAfter
  split
  · omega
  · rename_i active _
    by_cases hmem : projection active ∈ liveAfter projection order time
    · rw [Finset.card_erase_of_mem hmem]
      omega
    · rw [Finset.erase_eq_of_notMem hmem]
      omega

theorem grid_first_evaluation_work (d : ℕ) (_positive : 1 ≤ d) :
    2 * d * (2 * d - 1) + d ^ 2 ≤ 5 * d ^ 2 := by
  calc
    _ ≤ 2 * d * (2 * d) + d ^ 2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _
    _ = _ := by ring

end

end BudgetedCache
