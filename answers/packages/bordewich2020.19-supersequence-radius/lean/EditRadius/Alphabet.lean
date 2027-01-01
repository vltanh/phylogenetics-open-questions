module

public import EditRadius.Space

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem inst_inside {W : Word} {r : ℕ} {K A : Finset ℕ} {ss : List Slot} (i : ℕ)
    (xs : List ℕ) (hw : inside A W) (mem : ss ∈ listsOf (slotsOf W r K A) r) :
    inside A (inst W i ss xs) := by
  induction ss generalizing i xs with
  | nil =>
    rw [inst]
    exact fun c hc => hw c (List.mem_of_mem_drop hc)
  | cons s ss ih =>
    cases xs with
    | nil => simp [inst, inside]
    | cons x xs =>
      obtain ⟨size, valid⟩ := listsOf_mem.mp mem
      obtain ⟨head, tail⟩ := List.forall_mem_cons.mp valid
      have len : ss.length ≤ r := (Nat.le_succ _).trans size
      simp only [inst, inside, List.forall_mem_append]
      exact ⟨⟨fun c hc => hw c (List.mem_of_mem_take (List.mem_of_mem_drop hc)),
        (mem_slot.mp head).2.2.2⟩, ih _ _ (listsOf_mem.mpr ⟨len, tail⟩)⟩

/-- **Theorem D** (`ext:median`). Every median candidate uses only the specified alphabet. -/
theorem candidates_inside {I : Type} [Fintype I] {W : Word} {T : I → Word} {A : Finset ℕ}
    {r : ℕ} {X : Word} (hw : inside A W) (mem : X ∈ medCandidates W T A r) :
    inside A X := by
  obtain ⟨ss, hs, output⟩ := mem_biUnion.mp mem
  obtain ⟨J, _, rfl⟩ := mem_image.mp output
  exact inst_inside 0 ((greedy W r J 0 ss).getD []) hw hs

end EditRadius
