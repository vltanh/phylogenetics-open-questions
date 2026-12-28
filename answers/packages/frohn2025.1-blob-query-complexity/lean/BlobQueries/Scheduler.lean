module

public import BlobQueries.SchedulerDefs

@[expose] public section

noncomputable section

namespace BlobQueries.Consensus

open Finset

variable {α H : Type} [DecidableEq α]

variable [Policy α] {s t : Finset (Finset α)}

theorem order_set (s : Finset (Finset α)) : (Policy.order s).toFinset = s := by
  ext
  rw [List.mem_toFinset, Policy.mem]

theorem order_length (s : Finset (Finset α)) : (Policy.order s).length = s.card := by
  rw [← List.toFinset_card_of_nodup (Policy.nodup _), order_set]

theorem front (h : t ⊆ s) (hp : 3 ≤ s.card) :
    let xs := (Policy.order t ++ Policy.order (s \ t)).take 3
    xs.length = 3 ∧ xs.Nodup ∧ xs.toFinset ⊆ s ∧
      (if t.card ≤ 3 then t ⊆ xs.toFinset else xs.toFinset ⊆ t) := by
  have hd : (Policy.order t).Disjoint (Policy.order (s \ t)) := by
    intro z hz hz'
    exact (mem_sdiff.mp (Policy.mem.mp hz')).2 (Policy.mem.mp hz)
  have hn := (Policy.nodup t).append (Policy.nodup _) hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.length_take, List.length_append, order_length, card_sdiff_of_subset h]
    omega
  · exact hn.sublist (List.take_sublist _ _)
  · intro z hz
    rcases List.mem_append.mp (List.mem_of_mem_take (List.mem_toFinset.mp hz)) with e | e
    · exact h (Policy.mem.mp e)
    exact (mem_sdiff.mp (Policy.mem.mp e)).1
  by_cases hsmall : t.card ≤ 3
  · rw [ite_eq_left hsmall, List.take_append, List.take_of_length_le
      (show (Policy.order t).length ≤ 3 by rw [order_length]; exact hsmall),
      List.toFinset_append, order_set]
    exact Finset.subset_union_left
  rw [ite_eq_right hsmall, List.take_append_of_le_length
    (show 3 ≤ (Policy.order t).length by rw [order_length]; omega)]
  exact fun _ hz => Policy.mem.mp (List.mem_of_mem_take (List.mem_toFinset.mp hz))

end BlobQueries.Consensus
