import ScaledReconciliation.Cells
import ScaledReconciliation.PrefixCriterion

open scoped BigOperators
open ScaledReconciliation
noncomputable section
namespace ScaledReconciliationChallenge

universe u v
variable {ι : Type u} {κ : Type v}
variable (G : PrefixTree ι) (S : PrefixTree κ) (μ : ι → κ)

theorem domination_iff_meet_bound {α c : ℝ} (hc : EqualLeafOffsets G S μ α c) :
    LeafDistanceDomination G S μ α ↔
      ∀ i j, α * G.meet i j - c ≤ S.meet (μ i) (μ j) := by
  exact ScaledReconciliation.domination_iff_meet_bound G S μ hc

theorem leaf_criterion_iff [Nonempty ι] {α : ℝ} (hα : 0 < α) :
    Nonempty (Reconciliation G S μ α) ↔ LeafCriterion G S μ α := by
  exact ScaledReconciliation.leaf_criterion_iff G S μ hα

theorem reconciliation_unique {α : ℝ} (F H : Reconciliation G S μ α) :
    F.toFun = H.toFun := by
  exact ScaledReconciliation.reconciliation_unique G S μ F H

theorem reconciliation_depth {α c : ℝ} (F : Reconciliation G S μ α)
    (hc : EqualLeafOffsets G S μ α c) (p : G.Core) :
    S.depth (F.toFun p) = α * G.depth p.val - c := by
  exact ScaledReconciliation.reconciliation_depth G S μ F hc p

theorem reconciliation_affine_point {α c : ℝ} (F : Reconciliation G S μ α)
    (hc : EqualLeafOffsets G S μ α c) (i : ι) (t : ℝ)
    (ht0 : 0 ≤ t) (hti : t ≤ G.height i) :
    ∃ htiS : α * t - c ≤ S.height (μ i),
      F.toFun (G.coreRay i t ht0 hti) = S.rayPoint (μ i) (α * t - c) htiS := by
  exact ScaledReconciliation.reconciliation_affine_point G S μ F hc i t ht0 hti

theorem reconciliation_stem_bound {α c : ℝ} (hα : 0 < α)
    (F : Reconciliation G S μ α) (hc : EqualLeafOffsets G S μ α c)
    (p : G.Core) : -c ≤ S.depth (F.toFun p) := by
  exact ScaledReconciliation.reconciliation_stem_bound G S μ hα F hc p

theorem reconciliation_strict_ancestor {α : ℝ} (hα : 0 < α)
    (F : Reconciliation G S μ α) (p q : G.Core)
    (hanc : G.Ancestor p.val q.val) (hlt : G.depth p.val < G.depth q.val) :
    S.Ancestor (F.toFun p) (F.toFun q) ∧
      S.depth (F.toFun p) < S.depth (F.toFun q) := by
  exact ScaledReconciliation.reconciliation_strict_ancestor G S μ hα F p q hanc hlt

theorem dilationList_le_iff (pairs : List (ℝ × ℝ)) {α : ℝ} (hα : 0 ≤ α)
    (hpositive : ∀ p ∈ pairs, 0 < p.1) :
    dilationList pairs ≤ α ↔ PairDomination pairs α := by
  exact ScaledReconciliation.dilationList_le_iff pairs hα hpositive

theorem leaf_domination_iff_dilation {ι : Type u} {κ : Type v}
    [Fintype ι] [DecidableEq ι] (G : PrefixTree ι) (S : PrefixTree κ) (μ : ι → κ)
    (hsep : ∀ i j, i ≠ j → 0 < G.leafDistance i j) {α : ℝ} (hα : 0 ≤ α) :
    LeafDistanceDomination G S μ α ↔ dilationList (distancePairs G S μ) ≤ α := by
  exact ScaledReconciliation.leaf_domination_iff_dilation G S μ hsep hα

theorem commonOffsets_iff_reference {ι : Type u} (G S : RootChart ι) (i₀ : ι)
    (α x y : ℝ) :
    CommonOffsets G S α x y ↔ ReferenceEquations G S i₀ α (α*x) y := by
  exact ScaledReconciliation.commonOffsets_iff_reference G S i₀ α x y

theorem scaledAdmissible_iff {ι : Type u} (G : RootChart ι)
    {α z : ℝ} (hα : 0 < α) :
    G.ScaledAdmissible α z ↔ G.Admissible (z/α) := by
  exact ScaledReconciliation.scaledAdmissible_iff G hα

theorem commonOffsets_div_iff {ι : Type u} (G S : RootChart ι) (i₀ : ι)
    {α z y : ℝ} (hα : 0 < α) :
    CommonOffsets G S α (z/α) y ↔ ReferenceEquations G S i₀ α z y := by
  exact ScaledReconciliation.commonOffsets_div_iff G S i₀ hα

theorem reconciliation_cell_iff {ι : Type u} {κ : Type v}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (G : PrefixTree ι) (S : PrefixTree κ) (μ : ι → κ)
    (GC SC : RootChart ι) (i₀ : ι)
    (hsep : ∀ i j, i ≠ j → 0 < G.leafDistance i j)
    {α z y : ℝ} (hα : 0 < α)
    (hG : ∀ i, G.height i = GC.height (z/α) i)
    (hS : ∀ i, S.height (μ i) = SC.height y i) :
    (GC.Admissible (z/α) ∧ SC.Admissible y ∧ Nonempty (Reconciliation G S μ α)) ↔
      LinearCell GC SC i₀ (distancePairs G S μ) α z y := by
  exact ScaledReconciliation.reconciliation_cell_iff G S μ GC SC i₀ hsep hα hG hS

end ScaledReconciliationChallenge
end
