import CommonLevelOne.Defs

namespace CommonLevelOneChallenge

theorem eval_realize {α V : Type} (N : CommonLevelOne.Network α V) (tag : α → CommonLevelOne.RState)
    (σ : V → Bool) :
    CommonLevelOne.Tree.eval tag (N.realize σ) = N.eval tag σ := by
  sorry

theorem queryValid_of_valid {α V : Type} [DecidableEq α] (N : CommonLevelOne.Network α V)
    (tag : α → CommonLevelOne.RState) (valid : N.Valid)
    (tag_disjoint : ∀ a b, a ≠ b → Disjoint (CommonLevelOne.RState.mask (tag a))
      (CommonLevelOne.RState.mask (tag b))) : N.QueryValid tag := by
  sorry

theorem compile_correct {α V : Type} (N : CommonLevelOne.Network α V) (tag : α → CommonLevelOne.RState)
    (σ : V → Bool) (valid : N.QueryValid tag) :
    (N.compile tag).eval σ = N.eval tag σ := by
  sorry

theorem checks_iff {V : Type} (e f : CommonLevelOne.Expr V) (σ : V → Bool) :
    CommonLevelOne.Checks σ e f ↔ e.eval σ = f.eval σ := by
  sorry

theorem common_triples_iff {α V I : Type} [DecidableEq α]
    (N₀ : CommonLevelOne.Network α V) (N : I → CommonLevelOne.Network α V)
    (valid₀ : N₀.Valid) (valid : ∀ i, (N i).Valid) :
    (∃ σ, CommonLevelOne.CommonReadout N₀ N CommonLevelOne.tripleTag σ) ↔
      ∃ σ, CommonLevelOne.ParitySystem N₀ N CommonLevelOne.tripleTag σ := by
  sorry

theorem same_readout_iff {Q V : Type} (family : Q → CommonLevelOne.Expr V) (σ τ : V → Bool) :
    (∀ q, (family q).eval σ = (family q).eval τ) ↔
      ∀ v, CommonLevelOne.Expr.Active family v → σ v = τ v := by
  sorry

theorem odd_closed_walk_obstruction {W V : Type} (E : W → CommonLevelOne.Equation V) (u : Option V)
    (walk : CommonLevelOne.SignedWalk E u u true) : ¬ ∃ σ, ∀ e, (E e).Holds σ := by
  sorry

end CommonLevelOneChallenge
