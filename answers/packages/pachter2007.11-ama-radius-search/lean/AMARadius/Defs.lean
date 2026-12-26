module

public import Mathlib

set_option autoImplicit false

@[expose] public section

namespace AMARadius

open scoped BigOperators

abbrev Labeling {C : Type*} (L : C → Type*) := (c : C) → L c

noncomputable def changed {C : Type*} [Fintype C] {L : C → Type*}
    (a b : Labeling L) : Finset C := by
  classical
  exact Finset.univ.filter fun c => a c ≠ b c

noncomputable def distance {C : Type*} [Fintype C] {L : C → Type*}
    (a b : Labeling L) : ℕ :=
  (changed a b).card

noncomputable def risk {C : Type*} [Fintype C] {L : C → Type*}
    (p : (c : C) → L c → ℝ) (a : Labeling L) : ℝ :=
  ∑ c, (1 - p c (a c))

def LowerFor {E : Type*} [Fintype E] {P : E → Type*}
    (spend : (e : E) → P e → ℕ) (loss : (e : E) → P e → ℝ) (budget : ℕ) (h : ℝ) : Prop :=
  ∀ q : Labeling P, (∑ e, spend e (q e)) ≤ budget → h ≤ ∑ e, loss e (q e)

end AMARadius
