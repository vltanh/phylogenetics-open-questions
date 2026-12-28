import Mathlib

-- BEGIN SHARED DEFINITIONS
noncomputable section
namespace ScaledReconciliation

universe u v

/-- Leaf heights and shared-prefix depths of a rooted metric tree. -/
structure PrefixTree (ι : Type u) where
  height : ι → ℝ
  meet : ι → ι → ℝ
  height_nonneg : ∀ i, 0 ≤ height i
  meet_nonneg : ∀ i j, 0 ≤ meet i j
  meet_diag : ∀ i, meet i i = height i
  meet_symm : ∀ i j, meet i j = meet j i
  meet_le_height : ∀ i j, meet i j ≤ height i
  meet_trans : ∀ i j k, min (meet i j) (meet j k) ≤ meet i k

namespace PrefixTree

variable {ι : Type u} (T : PrefixTree ι)

def leafDistance (i j : ι) : ℝ := T.height i + T.height j - 2 * T.meet i j

/-- A representative of a point on one leaf ray, including the species stem. -/
structure Ray where
  leaf : ι
  level : ℝ
  le_height : level ≤ T.height leaf

def RayEq (p q : T.Ray) : Prop :=
  p.level = q.level ∧ p.level ≤ T.meet p.leaf q.leaf

def RayAncestor (p q : T.Ray) : Prop :=
  p.level ≤ q.level ∧ p.level ≤ T.meet p.leaf q.leaf

theorem prefix_trans {i j k : ι} {t : ℝ}
    (hij : t ≤ T.meet i j) (hjk : t ≤ T.meet j k) : t ≤ T.meet i k :=
  (le_min hij hjk).trans (T.meet_trans i j k)

theorem rayEq_refl (p : T.Ray) : T.RayEq p p := by
  exact ⟨rfl, by simpa only [T.meet_diag] using p.le_height⟩

theorem rayEq_symm {p q : T.Ray} (h : T.RayEq p q) : T.RayEq q p := by
  refine ⟨h.1.symm, ?_⟩
  calc
    q.level = p.level := h.1.symm
    _ ≤ T.meet p.leaf q.leaf := h.2
    _ = T.meet q.leaf p.leaf := T.meet_symm _ _

theorem rayEq_trans {p q r : T.Ray} (hpq : T.RayEq p q)
    (hqr : T.RayEq q r) : T.RayEq p r := by
  refine ⟨hpq.1.trans hqr.1, T.prefix_trans hpq.2 ?_⟩
  calc
    p.level = q.level := hpq.1
    _ ≤ T.meet q.leaf r.leaf := hqr.2

def raySetoid : Setoid T.Ray where
  r := T.RayEq
  iseqv := ⟨T.rayEq_refl, fun h => T.rayEq_symm h, fun h h' => T.rayEq_trans h h'⟩

def Point := Quotient T.raySetoid

def point (p : T.Ray) : T.Point := Quotient.mk T.raySetoid p

def depth (p : T.Point) : ℝ :=
  Quotient.liftOn p (fun a : T.Ray => a.level) (fun _ _ h => h.1)

@[simp] theorem depth_point (p : T.Ray) : T.depth (T.point p) = p.level := rfl

theorem rayAncestor_transport {p p' q q' : T.Ray}
    (hp : T.RayEq p p') (hq : T.RayEq q q') (h : T.RayAncestor p q) :
    T.RayAncestor p' q' := by
  have hlevel : p'.level ≤ q.level := by
    calc
      p'.level = p.level := hp.1.symm
      _ ≤ q.level := h.1
  refine ⟨hlevel.trans_eq hq.1, ?_⟩
  have hpq : p'.level ≤ T.meet p.leaf q.leaf := by
    calc
      p'.level = p.level := hp.1.symm
      _ ≤ T.meet p.leaf q.leaf := h.2
  exact T.prefix_trans (T.prefix_trans (T.rayEq_symm hp).2 hpq) (hlevel.trans hq.2)

theorem rayAncestor_congr {p p' q q' : T.Ray}
    (hp : T.RayEq p p') (hq : T.RayEq q q') :
    T.RayAncestor p q ↔ T.RayAncestor p' q' :=
  ⟨T.rayAncestor_transport hp hq,
    T.rayAncestor_transport (T.rayEq_symm hp) (T.rayEq_symm hq)⟩

def Ancestor (p q : T.Point) : Prop :=
  Quotient.liftOn₂ p q T.RayAncestor
    (fun _ _ _ _ hp hq => propext (T.rayAncestor_congr hp hq))

@[simp] theorem ancestor_point (p q : T.Ray) :
    T.Ancestor (T.point p) (T.point q) ↔ T.RayAncestor p q := Iff.rfl

def rayPoint (i : ι) (t : ℝ) (ht : t ≤ T.height i) : T.Point :=
  T.point ⟨i, t, ht⟩

@[simp] theorem depth_rayPoint (i : ι) (t : ℝ) (ht : t ≤ T.height i) :
    T.depth (T.rayPoint i t ht) = t := rfl

def leafPoint (i : ι) : T.Point := T.rayPoint i (T.height i) le_rfl

@[simp] theorem depth_leafPoint (i : ι) : T.depth (T.leafPoint i) = T.height i := rfl

/-- The finite gene tree: the nonnegative part of its ray realization. -/
def Core := {p : T.Point // 0 ≤ T.depth p}

def coreRay (i : ι) (t : ℝ) (ht0 : 0 ≤ t) (hti : t ≤ T.height i) : T.Core :=
  ⟨T.rayPoint i t hti, ht0⟩

def coreLeaf (i : ι) : T.Core := T.coreRay i (T.height i) (T.height_nonneg i) le_rfl

def coreRoot (i : ι) : T.Core := T.coreRay i 0 le_rfl (T.height_nonneg i)

def coreMeet (i j : ι) : T.Core :=
  T.coreRay i (T.meet i j) (T.meet_nonneg i j) (T.meet_le_height i j)

@[simp] theorem depth_coreRay (i : ι) (t : ℝ) (ht0 : 0 ≤ t)
    (hti : t ≤ T.height i) : T.depth (T.coreRay i t ht0 hti).val = t := rfl

@[simp] theorem depth_coreLeaf (i : ι) : T.depth (T.coreLeaf i).val = T.height i := rfl

@[simp] theorem depth_coreRoot (i : ι) : T.depth (T.coreRoot i).val = 0 := rfl

@[simp] theorem depth_coreMeet (i j : ι) :
    T.depth (T.coreMeet i j).val = T.meet i j := rfl

end PrefixTree

variable {ι : Type u} {κ : Type v}

/-- An arbitrary reconciliation, not assumed to have affine form. -/
structure Reconciliation (G : PrefixTree ι) (S : PrefixTree κ) (μ : ι → κ) (α : ℝ) where
  toFun : G.Core → S.Point
  leaf_preserving : ∀ i, toFun (G.coreLeaf i) = S.leafPoint (μ i)
  ancestor_preserving : ∀ p q, G.Ancestor p.val q.val →
    S.Ancestor (toFun p) (toFun q)
  scales_ancestor_distance : ∀ p q, G.Ancestor p.val q.val →
    S.depth (toFun q) - S.depth (toFun p) = α * (G.depth q.val - G.depth p.val)

def EqualLeafOffsets (G : PrefixTree ι) (S : PrefixTree κ) (μ : ι → κ)
    (α c : ℝ) : Prop := ∀ i, α * G.height i - S.height (μ i) = c

def LeafDistanceDomination (G : PrefixTree ι) (S : PrefixTree κ) (μ : ι → κ)
    (α : ℝ) : Prop := ∀ i j, S.leafDistance (μ i) (μ j) ≤ α * G.leafDistance i j

def LeafCriterion (G : PrefixTree ι) (S : PrefixTree κ) (μ : ι → κ)
    (α : ℝ) : Prop := ∃ c, EqualLeafOffsets G S μ α c ∧ LeafDistanceDomination G S μ α

end ScaledReconciliation
end


noncomputable section
namespace ScaledReconciliation

universe u

structure RootChart (ι : Type u) where
  base : ι → ℝ
  slope : ι → ℝ
  length : ℝ
  interior : Bool

def RootChart.height {ι : Type u} (C : RootChart ι) (x : ℝ) (i : ι) : ℝ :=
  C.base i + C.slope i * x

def RootChart.Admissible {ι : Type u} (C : RootChart ι) (x : ℝ) : Prop :=
  if C.interior then 0 < x ∧ x < C.length else x = 0

def RootChart.ScaledAdmissible {ι : Type u} (C : RootChart ι) (α z : ℝ) : Prop :=
  if C.interior then 0 < z ∧ z < α * C.length else z = 0

def CommonOffsets {ι : Type u} (G S : RootChart ι) (α x y : ℝ) : Prop :=
  ∃ c : ℝ, ∀ i, α * G.height x i - S.height y i = c

def ReferenceEquations {ι : Type u} (G S : RootChart ι) (i₀ : ι)
    (α z y : ℝ) : Prop :=
  ∀ i, α * (G.base i - G.base i₀) + (G.slope i - G.slope i₀) * z
    - (S.slope i - S.slope i₀) * y = S.base i - S.base i₀

/-- The fold includes zero even when no off-diagonal leaf pair exists. -/
def dilationList : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p :: ps => max (p.2 / p.1) (dilationList ps)

def PairDomination (pairs : List (ℝ × ℝ)) (α : ℝ) : Prop :=
  ∀ p ∈ pairs, p.2 ≤ α * p.1

def offDiagonalPairs (ι : Type u) [Fintype ι] [DecidableEq ι] : List (ι × ι) :=
  ((Finset.univ.toList : List ι).product Finset.univ.toList).filter (fun p => p.1 ≠ p.2)

def distancePairs {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (G : PrefixTree ι) (S : PrefixTree κ) (μ : ι → κ) : List (ℝ × ℝ) :=
  (offDiagonalPairs ι).map (fun p => (G.leafDistance p.1 p.2,
    S.leafDistance (μ p.1) (μ p.2)))

/-- Complete linear cell, including its root and positive-scale domain. -/
def LinearCell {ι : Type u} (G S : RootChart ι) (i₀ : ι)
    (pairs : List (ℝ × ℝ)) (α z y : ℝ) : Prop :=
  0 < α ∧ G.ScaledAdmissible α z ∧ S.Admissible y ∧
    ReferenceEquations G S i₀ α z y ∧ dilationList pairs ≤ α

end ScaledReconciliation
end
-- END SHARED DEFINITIONS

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
  sorry

theorem leaf_criterion_iff [Nonempty ι] {α : ℝ} (hα : 0 < α) :
    Nonempty (Reconciliation G S μ α) ↔ LeafCriterion G S μ α := by
  sorry

theorem reconciliation_unique {α : ℝ} (F H : Reconciliation G S μ α) :
    F.toFun = H.toFun := by
  sorry

theorem reconciliation_depth {α c : ℝ} (F : Reconciliation G S μ α)
    (hc : EqualLeafOffsets G S μ α c) (p : G.Core) :
    S.depth (F.toFun p) = α * G.depth p.val - c := by
  sorry

theorem reconciliation_affine_point {α c : ℝ} (F : Reconciliation G S μ α)
    (hc : EqualLeafOffsets G S μ α c) (i : ι) (t : ℝ)
    (ht0 : 0 ≤ t) (hti : t ≤ G.height i) :
    ∃ htiS : α * t - c ≤ S.height (μ i),
      F.toFun (G.coreRay i t ht0 hti) = S.rayPoint (μ i) (α * t - c) htiS := by
  sorry

theorem reconciliation_stem_bound {α c : ℝ} (hα : 0 < α)
    (F : Reconciliation G S μ α) (hc : EqualLeafOffsets G S μ α c)
    (p : G.Core) : -c ≤ S.depth (F.toFun p) := by
  sorry

theorem reconciliation_strict_ancestor {α : ℝ} (hα : 0 < α)
    (F : Reconciliation G S μ α) (p q : G.Core)
    (hanc : G.Ancestor p.val q.val) (hlt : G.depth p.val < G.depth q.val) :
    S.Ancestor (F.toFun p) (F.toFun q) ∧
      S.depth (F.toFun p) < S.depth (F.toFun q) := by
  sorry

theorem dilationList_le_iff (pairs : List (ℝ × ℝ)) {α : ℝ} (hα : 0 ≤ α)
    (hpositive : ∀ p ∈ pairs, 0 < p.1) :
    dilationList pairs ≤ α ↔ PairDomination pairs α := by
  sorry

theorem leaf_domination_iff_dilation {ι : Type u} {κ : Type v}
    [Fintype ι] [DecidableEq ι] (G : PrefixTree ι) (S : PrefixTree κ) (μ : ι → κ)
    (hsep : ∀ i j, i ≠ j → 0 < G.leafDistance i j) {α : ℝ} (hα : 0 ≤ α) :
    LeafDistanceDomination G S μ α ↔ dilationList (distancePairs G S μ) ≤ α := by
  sorry

theorem commonOffsets_iff_reference {ι : Type u} (G S : RootChart ι) (i₀ : ι)
    (α x y : ℝ) :
    CommonOffsets G S α x y ↔ ReferenceEquations G S i₀ α (α*x) y := by
  sorry

theorem scaledAdmissible_iff {ι : Type u} (G : RootChart ι)
    {α z : ℝ} (hα : 0 < α) :
    G.ScaledAdmissible α z ↔ G.Admissible (z/α) := by
  sorry

theorem commonOffsets_div_iff {ι : Type u} (G S : RootChart ι) (i₀ : ι)
    {α z y : ℝ} (hα : 0 < α) :
    CommonOffsets G S α (z/α) y ↔ ReferenceEquations G S i₀ α z y := by
  sorry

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
  sorry

end ScaledReconciliationChallenge
end
