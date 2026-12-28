module

public import LevelTwoWern.Defs

@[expose] public noncomputable section

namespace LevelTwoWern

open Finset Relation
open scoped Classical

abbrev TipPattern (N : Network) := ↥N.leaves → Bool
abbrev Gains (N : Network) := ↥N.genetic → Bool

/-- Gains only on the terminal edges of the indicated leaves. -/
def tipGains (N : Network) (b : TipPattern N) : Gains N := fun e =>
  if he : e.val.2 ∈ N.leaves then b ⟨e.val.2, he⟩ else false

/-- A gain is inherited along the switched tree, with no losses. -/
def observed (N : Network) (h : History) (z : Gains N) : TipPattern N := fun x =>
  decide (∃ e : N.genetic, z e = true ∧ Switch N h e.val.1 e.val.2 ∧
    ReflTransGen (Switch N h) e.val.2 x.val)

/-- Independent changes to the latent class template, sampled before the history. -/
def edgeLaw (N : Network) (δ : ℝ) (b : TipPattern N) (z : Gains N) : ℝ :=
  ∏ e, if z e = tipGains N b e then 1 - δ else δ

/-- Each column is the conditional leaf law for one latent class. -/
def binaryChannel (N : Network) {H : Type} [Fintype H] (route : H → History)
    (w : H → ℝ) (δ : ℝ) : Matrix (TipPattern N) (TipPattern N) ℝ :=
  Matrix.of fun a b => ∑ i, w i * ∑ z : Gains N,
    if observed N (route i) z = a then edgeLaw N δ b z else 0

end LevelTwoWern
