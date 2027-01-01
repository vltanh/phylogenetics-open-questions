module

public import EditRadius.Occurrence
public import EditRadius.Space

@[expose] public noncomputable section

namespace EditRadius

open Finset

def atomSlot (e : Event) : Slot := ⟨false,e.pos,e.read.toNat,e.emit.toList⟩

theorem slot_limit (r : ℕ) : 1 ≤ slotLimit r := by
  sorry

theorem atom_mem {W : Word} {r : ℕ} {K A : Finset ℕ} {e : Event}
    (label : (false,e.pos) ∈ labels W r K) (ok : ∀ c ∈ e.emit, c ∈ A) :
    atomSlot e ∈ slotsOf W r K A := by
  sorry

theorem describe_atom {W X : Word} {A K : Finset ℕ} {r i : ℕ}
    {l s : List Event} {e : Event} {ss : List Slot} {xs : List ℕ}
    (hl : legal i A 0 l) (hs : legal W.length A i (e::s))
    (label : (false,e.pos) ∈ labels W r K)
    (h : describes W X A K r (l++[e]) (advance e) s ss xs) :
    describes W X A K r l i (e::s) (atomSlot e::ss) (e.pos::xs) := by
  sorry

end EditRadius
