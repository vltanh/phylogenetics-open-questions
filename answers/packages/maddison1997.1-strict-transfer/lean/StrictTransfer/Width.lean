module

public import StrictTransfer.BagDefs

@[expose] public section

namespace StrictTransfer.Proof
open Finset

variable {V I : Type*} [DecidableEq V] (B : I → Finset V) (donors : Finset V)

theorem double_mem (i : I) (x : V) (b : Bool) :
    (x,b) ∈ doubleBags B donors i ↔ x ∈ B i ∨ b = true ∧ x ∈ donors := by
  cases b <;> simp [doubleBags,layer]

theorem double_capacity (i : I) :
    (doubleBags B donors i).card ≤ (B i).card + (B i).card + donors.card := by
  unfold doubleBags layer
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) card_image_le)

theorem double_traces {between : I → I → I → Prop} (h : traces between B) :
    traces between (doubleBags B donors) := by
  constructor
  · rintro ⟨x,b⟩
    obtain ⟨i,hi⟩ := h.1 x
    exact ⟨i,(double_mem B donors i x b).2 (Or.inl hi)⟩
  · rintro i j l ⟨x,b⟩ hbt hi hl
    rw [double_mem] at hi hl ⊢
    rcases hi with hi|hi
    · exact hl.imp_left (h.2 i j l x hbt hi)
    · exact Or.inr hi

theorem vertical (x y : V) (h : together B x y) (b : Bool) :
    together (doubleBags B donors) (x,b) (y,b) := by
  obtain ⟨i,a,c⟩ := h
  exact ⟨i,(double_mem B donors i x b).2 (Or.inl a),
    (double_mem B donors i y b).2 (Or.inl c)⟩

theorem matching {between : I → I → I → Prop} (h : traces between B) (x : V) :
    together (doubleBags B donors) (x,false) (x,true) := by
  obtain ⟨i,a⟩ := h.1 x
  exact ⟨i,(double_mem B donors i x false).2 (Or.inl a),
    (double_mem B donors i x true).2 (Or.inl a)⟩

theorem horizontal {between : I → I → I → Prop} (h : traces between B) (x y : V)
    (hy : y ∈ donors) : together (doubleBags B donors) (x,true) (y,true) := by
  obtain ⟨i,a⟩ := h.1 x
  exact ⟨i,(double_mem B donors i x true).2 (Or.inl a),
    (double_mem B donors i y true).2 (Or.inr ⟨rfl,hy⟩)⟩

end StrictTransfer.Proof
