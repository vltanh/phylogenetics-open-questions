import ScaledReconciliation.PrefixDefs

/-!
Complete leaf criterion, constructed ray map, and uniqueness.
Source-reviewed, not compiled. No assumed reconciliation or scalar risk bridge.
-/

noncomputable section
namespace ScaledReconciliation

universe u v

namespace PrefixTree

variable {ι : Type u} (T : PrefixTree ι)

theorem point_eq_iff (p q : T.Ray) : T.point p = T.point q ↔ T.RayEq p q :=
  Quotient.eq

theorem ancestor_depth_le {p q : T.Point} (h : T.Ancestor p q) :
    T.depth p ≤ T.depth q := by
  revert h
  refine Quotient.inductionOn₂ p q ?_
  intro a b h
  exact h.1

theorem coreRoot_eq (i j : ι) : T.coreRoot i = T.coreRoot j := by
  apply Subtype.ext
  apply Quotient.sound
  exact ⟨rfl, T.meet_nonneg i j⟩

theorem coreRoot_ancestor (i : ι) (p : T.Core) :
    T.Ancestor (T.coreRoot i).val p.val := by
  have h : ∀ q : T.Point, 0 ≤ T.depth q → T.Ancestor (T.coreRoot i).val q := by
    intro q
    refine Quotient.inductionOn q ?_
    intro a ha
    exact ⟨ha, T.meet_nonneg i a.leaf⟩
  exact h p.val p.property

theorem coreRay_ancestor_leaf (i : ι) (t : ℝ) (ht0 : 0 ≤ t)
    (hti : t ≤ T.height i) :
    T.Ancestor (T.coreRay i t ht0 hti).val (T.coreLeaf i).val := by
  change t ≤ T.height i ∧ t ≤ T.meet i i
  exact ⟨hti, by simpa only [T.meet_diag] using hti⟩

theorem coreMeet_ancestor_left (i j : ι) :
    T.Ancestor (T.coreMeet i j).val (T.coreLeaf i).val := by
  change T.meet i j ≤ T.height i ∧ T.meet i j ≤ T.meet i i
  exact ⟨T.meet_le_height i j, by simpa only [T.meet_diag] using T.meet_le_height i j⟩

theorem coreMeet_ancestor_right (i j : ι) :
    T.Ancestor (T.coreMeet i j).val (T.coreLeaf j).val := by
  change T.meet i j ≤ T.height j ∧ T.meet i j ≤ T.meet i j
  exact ⟨by simpa only [T.meet_symm i j] using T.meet_le_height j i, le_rfl⟩

theorem common_ancestor_depth_le_meet (p : T.Point) (i j : ι)
    (hi : T.Ancestor p (T.leafPoint i)) (hj : T.Ancestor p (T.leafPoint j)) :
    T.depth p ≤ T.meet i j := by
  revert hi hj
  refine Quotient.inductionOn p ?_
  intro a hi hj
  change a.level ≤ T.height i ∧ a.level ≤ T.meet a.leaf i at hi
  change a.level ≤ T.height j ∧ a.level ≤ T.meet a.leaf j at hj
  change a.level ≤ T.meet i j
  have hia : a.level ≤ T.meet i a.leaf := by
    calc
      a.level ≤ T.meet a.leaf i := hi.2
      _ = T.meet i a.leaf := T.meet_symm _ _
  exact T.prefix_trans hia hj.2

theorem ancestor_leaf_depth_ext (p q : T.Point) (i : ι)
    (hp : T.Ancestor p (T.leafPoint i)) (hq : T.Ancestor q (T.leafPoint i))
    (hd : T.depth p = T.depth q) : p = q := by
  revert hp hq hd
  refine Quotient.inductionOn₂ p q ?_
  intro a b hp hq hd
  change a.level ≤ T.height i ∧ a.level ≤ T.meet a.leaf i at hp
  change b.level ≤ T.height i ∧ b.level ≤ T.meet b.leaf i at hq
  change a.level = b.level at hd
  apply Quotient.sound
  refine ⟨hd, T.prefix_trans hp.2 ?_⟩
  calc
    a.level = b.level := hd
    _ ≤ T.meet b.leaf i := hq.2
    _ = T.meet i b.leaf := T.meet_symm _ _

theorem exists_coreRay (p : T.Core) :
    ∃ (i : ι) (t : ℝ) (ht0 : 0 ≤ t) (hti : t ≤ T.height i),
      p = T.coreRay i t ht0 hti := by
  obtain ⟨a, ha⟩ := Quotient.mk_surjective p.val
  have ha0 : 0 ≤ a.level := by
    change 0 ≤ T.depth (T.point a)
    rw [show T.point a = p.val from ha]
    exact p.property
  refine ⟨a.leaf, a.level, ha0, a.le_height, ?_⟩
  apply Subtype.ext
  exact ha.symm

end PrefixTree

variable {ι : Type u} {κ : Type v}
variable (G : PrefixTree ι) (S : PrefixTree κ) (μ : ι → κ)

/-- Pairwise leaf distances eliminate all gene-node compatibility constraints. -/
theorem domination_iff_meet_bound {α c : ℝ} (hc : EqualLeafOffsets G S μ α c) :
    LeafDistanceDomination G S μ α ↔
      ∀ i j, α * G.meet i j - c ≤ S.meet (μ i) (μ j) := by
  constructor
  · intro h i j
    have hi := hc i
    have hj := hc j
    have hij := h i j
    unfold PrefixTree.leafDistance at hij
    nlinarith
  · intro h i j
    have hi := hc i
    have hj := hc j
    have hij := h i j
    unfold PrefixTree.leafDistance
    nlinarith

theorem affine_below_leaf {α c : ℝ} (hα : 0 < α)
    (hc : EqualLeafOffsets G S μ α c) (i : ι) {t : ℝ}
    (ht : t ≤ G.height i) : α * t - c ≤ S.height (μ i) := by
  have hi := hc i
  have hmul := mul_le_mul_of_nonneg_left ht hα.le
  linarith

/-- The constructed map on representatives. No choice of descendant is fixed
in the reconciliation statement; compatibility is proved next. -/
def affineRay {α c : ℝ} (hα : 0 < α) (hc : EqualLeafOffsets G S μ α c)
    (p : G.Ray) : S.Ray :=
  ⟨μ p.leaf, α * p.level - c, affine_below_leaf G S μ hα hc p.leaf p.le_height⟩

theorem affineRay_compatible {α c : ℝ} (hα : 0 < α)
    (hc : EqualLeafOffsets G S μ α c) (hd : LeafDistanceDomination G S μ α)
    {p q : G.Ray} (hpq : G.RayEq p q) :
    S.RayEq (affineRay G S μ hα hc p) (affineRay G S μ hα hc q) := by
  refine ⟨by change α * p.level - c = α * q.level - c; rw [hpq.1], ?_⟩
  have hmeet := (domination_iff_meet_bound G S μ hc).mp hd p.leaf q.leaf
  have hmul := mul_le_mul_of_nonneg_left hpq.2 hα.le
  change α * p.level - c ≤ S.meet (μ p.leaf) (μ q.leaf)
  linarith

def affinePoint {α c : ℝ} (hα : 0 < α) (hc : EqualLeafOffsets G S μ α c)
    (hd : LeafDistanceDomination G S μ α) : G.Point → S.Point :=
  Quotient.map (affineRay G S μ hα hc) (fun _ _ h => affineRay_compatible G S μ hα hc hd h)

theorem affinePoint_depth {α c : ℝ} (hα : 0 < α)
    (hc : EqualLeafOffsets G S μ α c) (hd : LeafDistanceDomination G S μ α)
    (p : G.Point) :
    S.depth (affinePoint G S μ hα hc hd p) = α * G.depth p - c := by
  refine Quotient.inductionOn p ?_
  intro a
  rfl

theorem affinePoint_leaf {α c : ℝ} (hα : 0 < α)
    (hc : EqualLeafOffsets G S μ α c) (hd : LeafDistanceDomination G S μ α)
    (i : ι) :
    affinePoint G S μ hα hc hd (G.leafPoint i) = S.leafPoint (μ i) := by
  apply Quotient.sound
  change α * G.height i - c = S.height (μ i) ∧
    α * G.height i - c ≤ S.meet (μ i) (μ i)
  have hi := hc i
  constructor
  · linarith
  · rw [S.meet_diag]
    linarith

theorem affinePoint_ancestor {α c : ℝ} (hα : 0 < α)
    (hc : EqualLeafOffsets G S μ α c) (hd : LeafDistanceDomination G S μ α)
    {p q : G.Point} (hpq : G.Ancestor p q) :
    S.Ancestor (affinePoint G S μ hα hc hd p) (affinePoint G S μ hα hc hd q) := by
  revert hpq
  refine Quotient.inductionOn₂ p q ?_
  intro a b hab
  change a.level ≤ b.level ∧ a.level ≤ G.meet a.leaf b.leaf at hab
  change α * a.level - c ≤ α * b.level - c ∧
    α * a.level - c ≤ S.meet (μ a.leaf) (μ b.leaf)
  have hmul₁ := mul_le_mul_of_nonneg_left hab.1 hα.le
  have hmul₂ := mul_le_mul_of_nonneg_left hab.2 hα.le
  have hmeet := (domination_iff_meet_bound G S μ hc).mp hd a.leaf b.leaf
  constructor <;> linarith

/-- Existence is constructed on the quotient, then restricted to the gene core. -/
def affineReconciliation {α c : ℝ} (hα : 0 < α)
    (hc : EqualLeafOffsets G S μ α c) (hd : LeafDistanceDomination G S μ α) :
    Reconciliation G S μ α where
  toFun p := affinePoint G S μ hα hc hd p.val
  leaf_preserving i := affinePoint_leaf G S μ hα hc hd i
  ancestor_preserving _ _ h := affinePoint_ancestor G S μ hα hc hd h
  scales_ancestor_distance p q _ := by
    rw [affinePoint_depth, affinePoint_depth]
    ring

/-- Arbitrary reconciliations force one common offset at the gene root. -/
theorem reconciliation_offsets {α : ℝ} (F : Reconciliation G S μ α) (i₀ : ι) :
    EqualLeafOffsets G S μ α (-S.depth (F.toFun (G.coreRoot i₀))) := by
  intro i
  have h := F.scales_ancestor_distance (G.coreRoot i₀) (G.coreLeaf i)
    (G.coreRoot_ancestor i₀ (G.coreLeaf i))
  rw [F.leaf_preserving] at h
  simp only [PrefixTree.depth_leafPoint, PrefixTree.depth_coreLeaf,
    PrefixTree.depth_coreRoot, sub_zero] at h
  linarith

/-- Every admissible map has the affine depth formula; it is not an assumption. -/
theorem reconciliation_depth {α c : ℝ} (F : Reconciliation G S μ α)
    (hc : EqualLeafOffsets G S μ α c) (p : G.Core) :
    S.depth (F.toFun p) = α * G.depth p.val - c := by
  rcases G.exists_coreRay p with ⟨i, t, ht0, hti, rfl⟩
  have h := F.scales_ancestor_distance (G.coreRay i t ht0 hti) (G.coreLeaf i)
    (G.coreRay_ancestor_leaf i t ht0 hti)
  rw [F.leaf_preserving] at h
  simp only [PrefixTree.depth_leafPoint, PrefixTree.depth_coreLeaf,
    PrefixTree.depth_coreRay] at h ⊢
  have hi := hc i
  nlinarith

/-- The unbounded stem in the representation is only a convenience: every
image lies at or below the image gene root, whose depth is `-c`. -/
theorem reconciliation_stem_bound {α c : ℝ} (hα : 0 < α)
    (F : Reconciliation G S μ α) (hc : EqualLeafOffsets G S μ α c)
    (p : G.Core) : -c ≤ S.depth (F.toFun p) := by
  rw [reconciliation_depth G S μ F hc]
  have hmul := mul_nonneg hα.le p.property
  linarith

/-- Positive gene-edge lengths give proper ancestor images, as required by
the strictly positive-edge formulation of the original problem. -/
theorem reconciliation_strict_ancestor {α : ℝ} (hα : 0 < α)
    (F : Reconciliation G S μ α) (p q : G.Core)
    (hanc : G.Ancestor p.val q.val) (hlt : G.depth p.val < G.depth q.val) :
    S.Ancestor (F.toFun p) (F.toFun q) ∧
      S.depth (F.toFun p) < S.depth (F.toFun q) := by
  refine ⟨F.ancestor_preserving p q hanc, ?_⟩
  have h := F.scales_ancestor_distance p q hanc
  have hpos := mul_pos hα (sub_pos.mpr hlt)
  linarith

/-- Necessity of the pairwise distance inequality for arbitrary reconciliations. -/
theorem reconciliation_domination {α c : ℝ} (F : Reconciliation G S μ α)
    (hc : EqualLeafOffsets G S μ α c) : LeafDistanceDomination G S μ α := by
  apply (domination_iff_meet_bound G S μ hc).mpr
  intro i j
  have hi := F.ancestor_preserving (G.coreMeet i j) (G.coreLeaf i)
    (G.coreMeet_ancestor_left i j)
  have hj := F.ancestor_preserving (G.coreMeet i j) (G.coreLeaf j)
    (G.coreMeet_ancestor_right i j)
  rw [F.leaf_preserving] at hi hj
  have h := S.common_ancestor_depth_le_meet (F.toFun (G.coreMeet i j)) (μ i) (μ j) hi hj
  rw [reconciliation_depth G S μ F hc, PrefixTree.depth_coreMeet] at h
  exact h

/-- Complete criterion for finite gene-core to stem-augmented species maps. -/
theorem leaf_criterion_iff [Nonempty ι] {α : ℝ} (hα : 0 < α) :
    Nonempty (Reconciliation G S μ α) ↔ LeafCriterion G S μ α := by
  constructor
  · rintro ⟨F⟩
    let i₀ : ι := Classical.choice inferInstance
    let c : ℝ := -S.depth (F.toFun (G.coreRoot i₀))
    have hc : EqualLeafOffsets G S μ α c := reconciliation_offsets G S μ F i₀
    exact ⟨c, hc, reconciliation_domination G S μ F hc⟩
  · rintro ⟨c, hc, hd⟩
    exact ⟨affineReconciliation G S μ hα hc hd⟩

/-- A fixed rooted pair and positive scale has at most one reconciliation map. -/
theorem reconciliation_unique {α : ℝ} (F H : Reconciliation G S μ α) :
    F.toFun = H.toFun := by
  funext p
  rcases G.exists_coreRay p with ⟨i, t, ht0, hti, rfl⟩
  have hanc := G.coreRay_ancestor_leaf i t ht0 hti
  have hFanc := F.ancestor_preserving _ _ hanc
  have hHanc := H.ancestor_preserving _ _ hanc
  rw [F.leaf_preserving] at hFanc
  rw [H.leaf_preserving] at hHanc
  apply S.ancestor_leaf_depth_ext _ _ (μ i) hFanc hHanc
  have hF := F.scales_ancestor_distance _ _ hanc
  have hH := H.scales_ancestor_distance _ _ hanc
  rw [F.leaf_preserving] at hF
  rw [H.leaf_preserving] at hH
  linarith

/-- Explicit representative form of every reconciliation, including its
existence below the assigned species leaf. -/
theorem reconciliation_affine_point {α c : ℝ} (F : Reconciliation G S μ α)
    (hc : EqualLeafOffsets G S μ α c) (i : ι) (t : ℝ)
    (ht0 : 0 ≤ t) (hti : t ≤ G.height i) :
    ∃ htiS : α * t - c ≤ S.height (μ i),
      F.toFun (G.coreRay i t ht0 hti) = S.rayPoint (μ i) (α * t - c) htiS := by
  have hanc := F.ancestor_preserving _ _ (G.coreRay_ancestor_leaf i t ht0 hti)
  rw [F.leaf_preserving] at hanc
  have hdepth := reconciliation_depth G S μ F hc (G.coreRay i t ht0 hti)
  simp only [PrefixTree.depth_coreRay] at hdepth
  have htiS : α * t - c ≤ S.height (μ i) := by
    have h := S.ancestor_depth_le hanc
    simpa only [hdepth, PrefixTree.depth_leafPoint] using h
  refine ⟨htiS, S.ancestor_leaf_depth_ext _ _ (μ i) hanc ?_ ?_⟩
  · change α * t - c ≤ S.height (μ i) ∧ α * t - c ≤ S.meet (μ i) (μ i)
    exact ⟨htiS, by simpa only [S.meet_diag] using htiS⟩
  · simpa only [PrefixTree.depth_rayPoint] using hdepth

end ScaledReconciliation
end
