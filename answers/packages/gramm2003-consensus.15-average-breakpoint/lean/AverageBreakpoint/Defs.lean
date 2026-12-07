module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic

@[expose] public section

namespace AverageBreakpoint

open scoped BigOperators

def distance {E : Type*} [DecidableEq E] (A B : Finset E) : ℕ :=
  (A \ B).card

def cost {ι E : Type*} [Fintype ι] [DecidableEq E] (P : ι → Finset E) (M : Finset E) : ℕ :=
  ∑ i, distance (P i) M

def weight {ι E : Type*} [Fintype ι] [DecidableEq E] (P : ι → Finset E) (e : E) : ℕ :=
  ∑ i, if e ∈ P i then 1 else 0

def medium {ι E : Type*} [Fintype ι] [DecidableEq E] (P : ι → Finset E) : Finset E :=
  (Finset.univ.biUnion P).filter fun e =>
    Fintype.card ι < 2 * weight P e ∧ 6 * weight P e ≤ 5 * Fintype.card ι

def light {ι E : Type*} [Fintype ι] [DecidableEq E] (P : ι → Finset E) (M : Finset E) : Finset E :=
  M.filter fun e => 2 * weight P e ≤ Fintype.card ι

def tableSlots {E : Type*} (B : Finset E) (r ports : ℕ) (components : Finset E → ℕ) : ℕ :=
  if B.card > 8 * r then 0
  else ∑ F ∈ B.powerset, if components F ≤ 2 * r then 2 ^ components F * ports ^ 3 else 0

end AverageBreakpoint
