module

public import RFOrder.Marks
public import RFOrder.CountDefs

@[expose] public section

namespace RFOrder

open Finset
open scoped Classical

theorem incoming {V L : Type} (G : Net V L) (s h : V → Prop) (t : V → ℕ)
    (e : V → V → Prop) (law : ClosedMarks G s h) (ok : Admits G h)
    (between : ∀ a b, (cover G a b → e a b) ∧ (e a b → cover G a b ∨ Free G h t a b))
    (y : V) :
    (h y ↔ TwoIn e y) ↔
      (h y → ¬TwoIn (cover G) y → ∃ a, e a y ∧ ¬cover G a y) := by
  constructor
  · intro eq hy few
    obtain ⟨a,b,ea,eb,n⟩ := eq.mp hy
    by_cases c : cover G a y
    · exact ⟨b,eb,fun d => few ⟨a,b,c,d,n⟩⟩
    · exact ⟨a,ea,c⟩
  · intro rule
    constructor
    · intro hy
      by_cases c : TwoIn (cover G) y
      · obtain ⟨a,b,x,z,n⟩ := c
        exact ⟨a,b,(between _ _).1 x,(between _ _).1 z,n⟩
      · obtain ⟨x,cx⟩ := ok.1 y hy
        obtain ⟨a,u,w⟩ := rule hy c
        exact ⟨a,x,u,(between _ _).1 cx,fun m => w (m.symm ▸ cx)⟩
    · rintro ⟨x,z,a,b,n⟩
      rcases (between _ _).2 a with a|a
      · rcases (between _ _).2 b with b|b
        · exact law.multi y ⟨x,z,a,b,n⟩
        · exact b.2.2.1
      · exact a.2.2.1

theorem choices_count {V : Type} [Fintype V] (options : V → Finset V)
    (need : V → Prop) :
    Fintype.card ((y : V) → ↥(selections options need y)) =
      ∏ y, (2 ^ (options y).card - if need y then 1 else 0) := by
  rw [Fintype.card_pi]
  refine prod_congr rfl fun y _ => ?_
  rw [Fintype.card_coe,selections]
  by_cases h : need y
  · simp only [ite_eq_left h,card_erase_of_mem (show ∅ ∈ (options y).powerset by simp),card_powerset]
  · simp [h]

end RFOrder
