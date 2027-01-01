module

public import EditRadius.Occurrence
public import EditRadius.Space

@[expose] public noncomputable section

namespace EditRadius

open Finset

def atomSlot (e : Event) : Slot := ⟨false,e.pos,e.read.toNat,e.emit.toList⟩

theorem slot_limit (r : ℕ) : 1 ≤ slotLimit r := by
  unfold slotLimit D
  omega

theorem atom_mem {W : Word} {r : ℕ} {K A : Finset ℕ} {e : Event}
    (label : (false,e.pos) ∈ labels W r K) (ok : ∀ c ∈ e.emit, c ∈ A) :
    atomSlot e ∈ slotsOf W r K A := by
  refine mem_slot.mpr ⟨label, (Bool.toNat_le e.read).trans (slot_limit r), ?_, ?_⟩
  · change e.emit.toList.length ≤ slotLimit r
    apply le_trans _ (slot_limit r)
    cases e.emit <;> simp
  · exact fun c hc => ok c (Option.mem_toList.mp hc)

theorem describe_atom {W X : Word} {A K : Finset ℕ} {r i : ℕ}
    {l s : List Event} {e : Event} {ss : List Slot} {xs : List ℕ}
    (hl : legal i A 0 l) (hs : legal W.length A i (e::s))
    (label : (false,e.pos) ∈ labels W r K)
    (h : describes W X A K r (l++[e]) (advance e) s ss xs) :
    describes W X A K r l i (e::s) (atomSlot e::ss) (e.pos::xs) := by
  obtain ⟨size, labels, placedTail, eq, guard⟩ := h
  have he := (legal_iff.mp hs).1 e List.mem_cons_self
  refine ⟨Nat.succ_le_succ size, ?_, ?_, ?_, ?_⟩
  · exact List.forall_mem_cons.mpr ⟨atom_mem label he.2.2.2, labels⟩
  · rw [placed]
    exact ⟨⟨he.1, ⟨he.2.1, by simp [atomSlot]⟩, by simp⟩, placedTail⟩
  · rw [inst, part_cons le_rfl hs]
    exact congrArg (fun t => sl W i e.pos ++ e.emit.toList ++ t) eq
  · rw [guarded]
    refine ⟨by simp [atomSlot], ?_⟩
    have one : legal (advance e) A i [e] := ⟨⟨he.1, le_rfl, he.2.2⟩, trivial⟩
    have hi : i ≤ advance e := he.1.trans (Nat.le_add_right _ _)
    have empty : part W (advance e) (advance e) [] = [] := by
      simp [part, write, sl]
    rw [part_join (Nat.zero_le _) hi he.2.1 hl one, part_cons he.2.1 one, empty,
      List.append_nil, ← List.append_assoc] at guard
    exact guard

end EditRadius
