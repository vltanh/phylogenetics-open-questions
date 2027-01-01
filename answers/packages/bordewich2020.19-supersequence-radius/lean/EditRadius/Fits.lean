module

public import EditRadius.Index
public import EditRadius.Slices

@[expose] public noncomputable section

namespace EditRadius

open Finset

private theorem slot_position {W : Word} {r i : ℕ} {J : Finset Start} {ss : List Slot}
    {xs : List ℕ} (h : placed W r J i ss xs) (s : Slot) (hs : s ∈ ss) :
    ∃ x, canStart W r s x := by
  induction ss generalizing i xs with
  | nil => contradiction
  | cons a ss ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [placed] at h
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨x, h.1.2.1⟩
      exact ih h.2 hs

theorem node_fits {I : Type} {W : Word} {r : ℕ} {z : I → List Event} {ss : List Slot}
    {J : Finset Start} {xs : List ℕ} {K A : Finset ℕ}
    (mem : ss ∈ listsOf (slotsOf W r K A) r) (h : placed W r J 0 ss xs) :
    let N := nodeFor W r z ss J
    fits N.U N.A (D r) (exponentLimit r) r := by
  obtain ⟨size, valid⟩ := listsOf_mem.mp mem
  have d := full_description W r z ss J
  refine ⟨by unfold D; omega, size, ?_⟩
  intro i
  have hi : i.val < ss.length := i.isLt
  have hs : lookupSlot ss i.val ∈ ss := by
    have bound : i.val < ss.reverse.length := by simpa using hi
    rw [lookupSlot, List.getElem?_eq_getElem bound]
    exact List.mem_reverse.mp (List.getElem_mem bound)
  have len := (mem_slot.mp (valid _ hs)).2.2.1
  rw [d.partU i hi, d.partA i hi, periodAt, valueAt]
  by_cases free : freeAt J i.val (lookupSlot ss i.val)
  · obtain ⟨x, start⟩ := slot_position h _ hs
    rw [canStart, ite_eq_left free.1] at start
    obtain ⟨_, per, full, _⟩ := start
    rw [ite_eq_left free, ite_eq_left free, motif,
      sl_length (full.trans (edge_le ..)), Nat.add_sub_cancel_left]
    exact ⟨per.1, per.2.1, Nat.add_le_add_right len r⟩
  · simp [free, D, exponentLimit]

end EditRadius
