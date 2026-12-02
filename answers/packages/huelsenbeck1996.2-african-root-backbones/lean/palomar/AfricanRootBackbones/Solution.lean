module

public import AfricanRootBackbones.Results

@[expose] public section

namespace AfricanRootBackbonesChallenge

open AfricanRootBackbones

theorem penny_pattern_iff_depth {α : Type} [DecidableEq α]
    (X B : Finset α) (t : Tree α) (hValid : t.validOn X)
    (hSize : 2 ≤ X.card) (hTarget : B.Nonempty) (hSubset : B ⊆ X) :
    pennyPattern B t ↔ 2 ≤ targetDepth B t := by
  exact AfricanRootBackbones.penny_pattern_iff_depth X B t hValid hSize hTarget hSubset

theorem witness_lists_eq {α : Type} [DecidableEq α]
    (A : Finset α) (d : ℕ) (witnesses : List α) :
    witnesses ∈ witnessLists d A ↔
      witnesses.length = d ∧ witnesses.Nodup ∧ (∀ a ∈ witnesses, a ∈ A) := by
  exact AfricanRootBackbones.witness_lists_eq A d witnesses

theorem depth_iff_backbone {α : Type} [DecidableEq α]
    (X B : Finset α) (t : Tree α) (d : ℕ) (hValid : t.validOn X)
    (hSize : 2 ≤ X.card) (hTarget : B.Nonempty) (hSubset : B ⊆ X) :
    d ≤ targetDepth B t ↔
      ∃ witnesses ∈ witnessLists d (X \ B), displaysBackbone B witnesses t := by
  exact AfricanRootBackbones.depth_iff_backbone X B t d hValid hSize hTarget hSubset

theorem backbone_iff_splits {α : Type} [DecidableEq α]
    (X B : Finset α) (t : Tree α) (o : α) (d : ℕ) (witnesses : List α)
    (hValid : t.validOn X) (hSize : 2 ≤ X.card) (hTarget : B.Nonempty)
    (hSubset : B ⊆ X) (hOutgroup : o ∉ X)
    (hWitnesses : witnesses ∈ witnessLists d (X \ B)) :
    displaysBackbone B witnesses t ↔ displaysSpineSplits B o witnesses t := by
  exact AfricanRootBackbones.backbone_iff_splits X B t o d witnesses hValid hSize hTarget hSubset hOutgroup hWitnesses

theorem witness_count {α : Type} [DecidableEq α] (A : Finset α) (d : ℕ) :
    (witnessLists d A).card = A.card.descFactorial d := by
  exact AfricanRootBackbones.witness_count A d

theorem no_single_clade (positive : Bool) (cluster : Finset FourTip) :
    ¬ ∀ t : Tree FourTip, t.validOn Finset.univ →
      (2 ≤ targetDepth fourTarget t ↔ cladeConstraint positive cluster t) := by
  exact AfricanRootBackbones.no_single_clade positive cluster

theorem constrained_profile {α : Type} [DecidableEq α]
    (X B : Finset α) (space : Finset (Tree α)) (d : ℕ) (score : Tree α → ℝ)
    (hValid : ∀ t ∈ space, t.validOn X) (hSize : 2 ≤ X.card)
    (hTarget : B.Nonempty) (hSubset : B ⊆ X)
    (hFeasible : ∃ t ∈ space, d ≤ targetDepth B t) :
    sSup {r : ℝ | ∃ t ∈ space, d ≤ targetDepth B t ∧ score t = r} =
      sSup {m : ℝ | ∃ witnesses ∈ witnessLists d (X \ B),
        (∃ t ∈ space, displaysBackbone B witnesses t) ∧
        m = sSup {r : ℝ | ∃ t ∈ space, displaysBackbone B witnesses t ∧ score t = r}} := by
  exact AfricanRootBackbones.constrained_profile X B space d score hValid hSize hTarget hSubset hFeasible

theorem unconstrained_geography {α : Type} [DecidableEq α]
    (X B : Finset α) (t : Tree α) (hValid : t.validOn X) (hSize : 2 ≤ X.card) :
    ∃ state : List Bool → Bool,
      state [] = false ∧
      ∀ a path, isLeafPath t a path → state path = decide (a ∈ B) := by
  exact AfricanRootBackbones.unconstrained_geography X B t hValid hSize

end AfricanRootBackbonesChallenge
