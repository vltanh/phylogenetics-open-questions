import Mathlib

/-!
Prefix-ray geometry for scaled isometric reconciliation.

Source-reviewed draft for Lean 4.37.0-rc1; not compiled.  The species
realization includes arbitrary negative depths (an available ancestral stem).
The gene domain below is its nonnegative core, not an augmented gene stem.
-/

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
-- END SHARED DEFINITIONS
