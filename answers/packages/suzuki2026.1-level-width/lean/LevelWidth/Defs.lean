module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

namespace LevelWidth

def cap (k n : ℕ) : ℕ := min (k + 1) n

def Arc {V : Type*} (kept : V → V → Prop) (a b : V) : Prop := kept a b

/-- Short paths formed by the two ways through the binary gadget. -/
def GadgetRoute {V : Type*} (kept : V → V → Prop) (u p q r v : V) : Prop :=
  (Arc kept u p ∧ Arc kept p r ∧ Arc kept r v) ∨
  (Arc kept u p ∧ Arc kept p q ∧ Arc kept q r ∧ Arc kept r v)

end LevelWidth
