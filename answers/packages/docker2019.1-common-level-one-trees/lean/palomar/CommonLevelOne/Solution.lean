import CommonLevelOne.Main

namespace CommonLevelOneChallenge

theorem eval_realize {α V : Type} (N : CommonLevelOne.Network α V) (tag : α → CommonLevelOne.RState)
    (σ : V → Bool) :
    CommonLevelOne.Tree.eval tag (N.realize σ) = N.eval tag σ := by
  exact CommonLevelOne.Network.eval_realize N tag σ

theorem queryValid_of_valid {α V : Type} [DecidableEq α] (N : CommonLevelOne.Network α V)
    (tag : α → CommonLevelOne.RState) (valid : N.Valid)
    (tag_disjoint : ∀ a b, a ≠ b → Disjoint (CommonLevelOne.RState.mask (tag a))
      (CommonLevelOne.RState.mask (tag b))) : N.QueryValid tag := by
  exact CommonLevelOne.Network.queryValid_of_valid N tag valid tag_disjoint

theorem compile_correct {α V : Type} (N : CommonLevelOne.Network α V) (tag : α → CommonLevelOne.RState)
    (σ : V → Bool) (valid : N.QueryValid tag) :
    (N.compile tag).eval σ = N.eval tag σ := by
  exact CommonLevelOne.Network.compile_correct N tag σ valid

theorem checks_iff {V : Type} (e f : CommonLevelOne.Expr V) (σ : V → Bool) :
    CommonLevelOne.Checks σ e f ↔ e.eval σ = f.eval σ := by
  exact CommonLevelOne.checks_iff e f σ

theorem common_triples_iff {α V I : Type} [DecidableEq α]
    (N₀ : CommonLevelOne.Network α V) (N : I → CommonLevelOne.Network α V)
    (valid₀ : N₀.Valid) (valid : ∀ i, (N i).Valid) :
    (∃ σ, CommonLevelOne.CommonReadout N₀ N CommonLevelOne.tripleTag σ) ↔
      ∃ σ, CommonLevelOne.ParitySystem N₀ N CommonLevelOne.tripleTag σ := by
  exact CommonLevelOne.common_triples_iff N₀ N valid₀ valid

theorem same_readout_iff {Q V : Type} (family : Q → CommonLevelOne.Expr V) (σ τ : V → Bool) :
    (∀ q, (family q).eval σ = (family q).eval τ) ↔
      ∀ v, CommonLevelOne.Expr.Active family v → σ v = τ v := by
  exact CommonLevelOne.Expr.same_readout_iff family σ τ

theorem odd_closed_walk_obstruction {W V : Type} (E : W → CommonLevelOne.Equation V) (u : Option V)
    (walk : CommonLevelOne.SignedWalk E u u true) : ¬ ∃ σ, ∀ e, (E e).Holds σ := by
  exact CommonLevelOne.odd_closed_walk_obstruction E u walk

end CommonLevelOneChallenge
