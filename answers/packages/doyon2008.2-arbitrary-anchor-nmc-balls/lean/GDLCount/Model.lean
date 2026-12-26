module

public import GDLCount.Defs

@[expose] public section

namespace GDLCount

 theorem compatible_trans {a b c : Cell}
    (hab : compatible a b) (hbc : compatible b c) : compatible a c := by
  refine ⟨hab.1.trans hbc.1, ?_⟩
  rcases hab.2 with hne | hedge
  · by_cases hac : a.path = c.path
    · have hba : b.path <+: a.path := by simpa [hac] using hbc.1
      exact False.elim (hne (hab.1.sublist.eq_of_length_le hba.length_le))
    · exact Or.inl hac
  · exact Or.inr hedge

 theorem losses_le_card (v : Finset Path) (c d : Cell) : losses v c d ≤ v.card := by
  classical
  exact Finset.card_filter_le _ _

namespace Tree

variable {C : Type*} {allowed : Tree → C → Prop} {rel : C → C → Prop}

 theorem below_root {t : Tree} {a : Assignment C t} {c : C}
    (h : Below rel c t a) : rel c (root t a) := by
  cases t with
  | leaf _ => exact h
  | fork _ _ => exact h.1

 theorem local_below (htrans : ∀ {a b c : C}, rel a b → rel b c → rel a c)
    (t : Tree) (a : Assignment C t) (h : Local allowed rel t a)
    (c : C) (hc : rel c (root t a)) : Below rel c t a := by
  induction t with
  | leaf x => exact hc
  | fork l r il ir =>
    exact ⟨hc, il a.2.1 h.2.2.2.1 (htrans hc h.2.1),
      ir a.2.2 h.2.2.2.2 (htrans hc h.2.2.1)⟩

 theorem global_iff_local
    (htrans : ∀ {a b c : C}, rel a b → rel b c → rel a c)
    (t : Tree) (a : Assignment C t) :
    Global allowed rel t a ↔ Local allowed rel t a := by
  induction t with
  | leaf x => rfl
  | fork l r il ir =>
    constructor
    · intro h
      exact ⟨h.1, below_root h.2.1, below_root h.2.2.1,
        (il a.2.1).mp h.2.2.2.1, (ir a.2.2).mp h.2.2.2.2⟩
    · intro h
      exact ⟨h.1, local_below (allowed := allowed) (rel := rel) htrans l a.2.1 h.2.2.2.1 a.1 h.2.1,
        local_below (allowed := allowed) (rel := rel) htrans r a.2.2 h.2.2.2.2 a.1 h.2.2.1,
        (il a.2.1).mpr h.2.2.2.1, (ir a.2.2).mpr h.2.2.2.2⟩

end Tree
end GDLCount
