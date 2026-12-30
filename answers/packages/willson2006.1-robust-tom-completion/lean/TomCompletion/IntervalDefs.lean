module

public import TomCompletion.Defs
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Fintype.WithTopBot

@[expose] public section
namespace TomCompletion

noncomputable section

/-- Closed nonempty intervals of a finite chain. -/
structure Segment (n : ℕ) where
  lo : ℕ
  hi : ℕ
  valid : lo ≤ hi
  bound : hi < n
  deriving DecidableEq

variable {n : ℕ}

instance : Fintype (Segment n) :=
  Fintype.ofInjective
    (fun x => (⟨x.lo, x.valid.trans_lt x.bound⟩, ⟨x.hi, x.bound⟩) : Segment n → Fin n × Fin n)
    (by
      intro x y h
      have hl : x.lo = y.lo := congrArg (fun z : Fin n × Fin n => z.1.val) h
      have hr : x.hi = y.hi := congrArg (fun z : Fin n × Fin n => z.2.val) h
      cases x
      cases y
      simp_all)

instance : LE (Segment n) := ⟨fun x y => x.lo ≤ y.lo ∧ y.hi ≤ x.hi⟩

instance : SemilatticeInf (Segment n) where
  le_refl := fun _ => ⟨le_rfl, le_rfl⟩
  le_trans := fun _ _ _ h g => ⟨h.1.trans g.1, g.2.trans h.2⟩
  le_antisymm := by
    intro x y h g
    have hl := le_antisymm h.1 g.1
    have hr := le_antisymm g.2 h.2
    cases x
    cases y
    simp_all
  inf := fun x y => ⟨min x.lo y.lo, max x.hi y.hi,
    (min_le_left _ _).trans (x.valid.trans (le_max_left _ _)),
    max_lt x.bound y.bound⟩
  inf_le_left := fun _ _ => ⟨min_le_left _ _, le_max_left _ _⟩
  inf_le_right := fun _ _ => ⟨min_le_right _ _, le_max_right _ _⟩
  le_inf := fun _ _ _ h g => ⟨le_min h.1 g.1, max_le h.2 g.2⟩

abbrev Hull (n : ℕ) := WithBot (Segment n)

def extremes (x : Segment n) : Sym2 (Fin n) :=
  s(⟨x.lo, x.valid.trans_lt x.bound⟩, ⟨x.hi, x.bound⟩)

def endpoint : Option (Fin n) → Hull n
  | none => ⊥
  | some i => ↑(⟨i.val, i.val, le_rfl, i.isLt⟩ : Segment n)

def unitWeight (x : Hull n) : ℝ := if x = ⊥ then 0 else 1

end

end TomCompletion
