import UltrametricPAM.Metric
import Mathlib.Algebra.BigOperators.Group.List.Defs

/-! Finite stem placements via clipped ultrametrics on one hierarchy. -/
noncomputable section
namespace UltrametricPAM

/-- Clipping at height `r` preserves the hierarchy. -/
def clipHeights : {t : Shape} → Heights t → ℝ → Heights t
  | .leaf, _, _ => ()
  | .node _ _, h, r => (max (h.1 - r) 0, clipHeights h.2.1 r, clipHeights h.2.2 r)

def placementDistance {t : Shape} (h : Heights t) (r : ℝ) (a j : Leaf t) : ℝ :=
  max r (leafDistance h a j) - r / 2

def placementNearest {t : Shape} (h : Heights t) (r : ℝ) (s : Selection t)
    (a : Leaf t) (b : ℝ) : ℝ :=
  nearest (clipHeights h r) s a (max (b-r) 0) + r / 2

/-- One layer assigns mass to anchors at a common height; singleton masses suffice. -/
abbrev Layer (t : Shape) := ℝ × (Leaf t → ℝ)

def ValidLayer {t : Shape} (p : Layer t) : Prop := 0 ≤ p.1 ∧ ∀ a, 0 ≤ p.2 a

def layerCost {t : Shape} (h : Heights t) (b : ℝ) (p : Layer t) (s : Selection t) : ℝ :=
  adcl (clipHeights h p.1) p.2 s (max (b-p.1) 0) + (p.1/2) * leafSum p.2

def layerBaseline {t : Shape} (b : ℝ) (p : Layer t) : ℝ :=
  (max (b-p.1) 0) * leafSum p.2 + (p.1/2) * leafSum p.2

def zeroWeights : (t : Shape) → Weights t
  | .leaf => 0
  | .node l r => (0,zeroWeights l,zeroWeights r)

def addWeights : {t : Shape} → Weights t → Weights t → Weights t
  | .leaf, u, v => u+v
  | .node _ _, u, v => (u.1+v.1,addWeights u.2.1 v.2.1,addWeights u.2.2 v.2.2)

def placementWeights {t : Shape} (h : Heights t) (b : ℝ) : List (Layer t) → Weights t
  | [] => zeroWeights t
  | p::ps => addWeights (coverageWeights (clipHeights h p.1) p.2 (max (b-p.1) 0))
      (placementWeights h b ps)

def placementCost {t : Shape} (h : Heights t) (b : ℝ)
    (ps : List (Layer t)) (s : Selection t) : ℝ :=
  (ps.map (fun p => layerCost h b p s)).sum

def placementBaseline {t : Shape} (b : ℝ) (ps : List (Layer t)) : ℝ :=
  (ps.map (layerBaseline b)).sum

def PlacementLocalBound {t : Shape} (h : Heights t) (b : ℝ)
    (ps : List (Layer t)) (s : Selection t) (epsilon : ℝ) : Prop :=
  ∀ s', count s' = count s → diff s s' = 1 →
    placementCost h b ps s ≤ placementCost h b ps s' + epsilon

theorem clipHeights_bound {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (r : ℝ) : HeightBound (clipHeights h r) (max (b-r) 0) := by
  induction t generalizing b with
  | leaf => exact le_max_right _ _
  | node l q il iq =>
    exact ⟨max_le_max (sub_le_sub_right hb.1 r) le_rfl, il _ _ hb.2.1, iq _ _ hb.2.2⟩

theorem leafDistance_clip {t : Shape} (h : Heights t) (r : ℝ) (hr : 0 ≤ r)
    (a j : Leaf t) : leafDistance (clipHeights h r) a j = max (leafDistance h a j-r) 0 := by
  induction t with
  | leaf =>
    change (0 : ℝ) = max (0-r) 0
    exact (max_eq_right (by linarith : (0:ℝ)-r ≤ 0)).symm
  | node l q il iq =>
    cases a <;> cases j
    · exact il _ _ _
    · rfl
    · rfl
    · exact iq _ _ _

theorem placementDistance_eq_clip {t : Shape} (h : Heights t) (r : ℝ) (hr : 0 ≤ r)
    (a j : Leaf t) : placementDistance h r a j = leafDistance (clipHeights h r) a j + r/2 := by
  rw [placementDistance, leafDistance_clip h r hr]
  by_cases hd : r ≤ leafDistance h a j
  · rw [max_eq_right hd, max_eq_left (sub_nonneg.mpr hd)]; ring
  · have hd' : leafDistance h a j ≤ r := le_of_not_ge hd
    rw [max_eq_left hd', max_eq_right (sub_nonpos.mpr hd')]; ring

theorem placementDistance_nonnegative {t : Shape} (h : Heights t) (r : ℝ) (hr : 0 ≤ r)
    (a j : Leaf t) : 0 ≤ placementDistance h r a j := by
  have hh : r ≤ max r (leafDistance h a j) := le_max_left _ _
  unfold placementDistance
  linarith

/-- Different descendant anchors describe the same point at height `r/2`. -/
theorem placementDistance_anchor_invariant {t : Shape} (h : Heights t) (b : ℝ)
    (hb : HeightBound h b) (r : ℝ) (a a' j : Leaf t) (ha : leafDistance h a a' ≤ r) :
    placementDistance h r a j = placementDistance h r a' j := by
  have aux (x y : Leaf t) (hxy : leafDistance h x y ≤ r) :
      max r (leafDistance h x j) ≤ max r (leafDistance h y j) := by
    apply max_le
    · exact le_max_left _ _
    · exact (leafDistance_ultra h b hb x y j).trans (max_le_max hxy le_rfl)
  have he := le_antisymm (aux a a' ha)
    (aux a' a (by simpa only [leafDistance_symm h a' a] using ha))
  unfold placementDistance
  rw [he]

/-- The placement routine is the actual minimum of the explicit point-to-leaf distances. -/
theorem placementNearest_spec {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (r : ℝ) (hr : 0 ≤ r) (s : Selection t) (hs : 0 < count s) (a : Leaf t) :
    (∃ j, selected s j = true ∧ placementNearest h r s a b = placementDistance h r a j) ∧
    (∀ j, selected s j = true → placementNearest h r s a b ≤ placementDistance h r a j) := by
  obtain ⟨⟨j,hj,he⟩,hle⟩ := nearest_spec (clipHeights h r) (max (b-r) 0)
    (clipHeights_bound h b hb r) s hs a
  constructor
  · refine ⟨j,hj,?_⟩
    rw [placementNearest, placementDistance_eq_clip h r hr, he]
  · intro j hj
    rw [placementNearest, placementDistance_eq_clip h r hr]
    have hh := hle j hj
    linarith

theorem leafSum_add {t : Shape} (f g : Leaf t → ℝ) :
    leafSum (fun a => f a + g a) = leafSum f + leafSum g := by
  induction t with
  | leaf => rfl
  | node l r il ir => simp only [leafSum, il, ir]; ring

/-- Each layer is a weighted sum of the certified placement minima. -/
theorem layerCost_eq_minima {t : Shape} (h : Heights t) (b : ℝ) (p : Layer t)
    (s : Selection t) :
    layerCost h b p s = leafSum (fun a => p.2 a * placementNearest h p.1 s a b) := by
  simp only [layerCost, adcl, placementNearest, mul_add, leafSum_add, leafSum_mul_const]

theorem value_zeroWeights {t : Shape} (s : Selection t) : value (zeroWeights t) s = 0 := by
  induction t with
  | leaf => cases s <;> simp [value,zeroWeights,bonus,count]
  | node l r il ir => simp [value,zeroWeights,bonus,il,ir]

theorem value_addWeights {t : Shape} (u v : Weights t) (s : Selection t) :
    value (addWeights u v) s = value u s + value v s := by
  induction t with
  | leaf => cases s <;> simp [value,addWeights,bonus,count]
  | node l r il ir =>
    simp only [value,addWeights,il,ir,bonus]
    split_ifs <;> ring

theorem zeroWeights_nonnegative (t : Shape) : Nonnegative (zeroWeights t) := by
  induction t with
  | leaf => exact le_rfl
  | node l r il ir => exact ⟨le_rfl,il,ir⟩

theorem addWeights_nonnegative {t : Shape} (u v : Weights t)
    (hu : Nonnegative u) (hv : Nonnegative v) : Nonnegative (addWeights u v) := by
  induction t with
  | leaf => exact add_nonneg hu hv
  | node l r il ir => exact ⟨add_nonneg hu.1 hv.1, il _ _ hu.2.1 hv.2.1, ir _ _ hu.2.2 hv.2.2⟩

theorem placementWeights_nonnegative {t : Shape} (h : Heights t) (b : ℝ)
    (hb : HeightBound h b) (ps : List (Layer t)) (hp : ∀ p ∈ ps, ValidLayer p) :
    Nonnegative (placementWeights h b ps) := by
  induction ps with
  | nil => exact zeroWeights_nonnegative t
  | cons p ps ih =>
    have hvalid := hp p (by simp)
    exact addWeights_nonnegative _ _
      (coverage_nonnegative _ _ (clipHeights_bound h b hb p.1) _ hvalid.2)
      (ih (fun q hq => hp q (by simp [hq])))

/-- Exact reduction of a finite placement mixture to a nonnegative laminar valuation. -/
theorem placement_coverage_identity {t : Shape} (h : Heights t) (b : ℝ)
    (ps : List (Layer t)) (s : Selection t) :
    value (placementWeights h b ps) s = placementBaseline b ps - placementCost h b ps s := by
  induction ps with
  | nil => simp [placementWeights,placementBaseline,placementCost,value_zeroWeights]
  | cons p ps ih =>
    simp only [placementWeights,value_addWeights,coverage_identity,ih,
      placementBaseline,placementCost,List.map_cons,List.sum_cons,layerBaseline,layerCost]
    ring

/-- The quantitative PAM certificate also holds for arbitrary finite stem-placement layers. -/
theorem placement_global_gap {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (ps : List (Layer t)) (hp : ∀ p ∈ ps, ValidLayer p) (s : Selection t) (epsilon : ℝ)
    (hl : PlacementLocalBound h b ps s epsilon) (o : Selection t) (hc : count o = count s) :
    placementCost h b ps s ≤ placementCost h b ps o + (diff s o : ℝ) * epsilon := by
  have hv : LocalBound (placementWeights h b ps) s epsilon := by
    intro s' hc' hd
    have hh := hl s' hc' hd
    simp only [placement_coverage_identity]
    linarith
  have hh := local_global_gap (placementWeights h b ps)
    (placementWeights_nonnegative h b hb ps hp) s epsilon hv o hc
  simp only [placement_coverage_identity] at hh
  linarith

theorem placement_local_is_global {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (ps : List (Layer t)) (hp : ∀ p ∈ ps, ValidLayer p) (s : Selection t)
    (hl : PlacementLocalBound h b ps s 0) (o : Selection t) (hc : count o = count s) :
    placementCost h b ps s ≤ placementCost h b ps o := by
  simpa using placement_global_gap h b hb ps hp s 0 hl o hc

theorem placement_global_gap_card {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (ps : List (Layer t)) (hp : ∀ p ∈ ps, ValidLayer p) (s : Selection t) (epsilon : ℝ)
    (hepsilon : 0 ≤ epsilon) (hl : PlacementLocalBound h b ps s epsilon)
    (o : Selection t) (hc : count o = count s) :
    placementCost h b ps s ≤ placementCost h b ps o + (count s : ℝ) * epsilon := by
  have hd : (diff s o : ℝ) ≤ (count s : ℝ) := by exact_mod_cast diff_le_count s o
  have hg := placement_global_gap h b hb ps hp s epsilon hl o hc
  have hm := mul_le_mul_of_nonneg_right hd hepsilon
  linarith

theorem placement_perturbed_global_gap {t : Shape} (h : Heights t) (b : ℝ)
    (hb : HeightBound h b) (ps : List (Layer t)) (hp : ∀ p ∈ ps, ValidLayer p)
    (s : Selection t) (approx : Selection t → ℝ) (epsilon eta : ℝ)
    (close : ∀ a, count a = count s → |approx a - placementCost h b ps a| ≤ eta)
    (hl : ∀ a, count a = count s → diff s a = 1 → approx s ≤ approx a + epsilon)
    (o : Selection t) (hc : count o = count s) :
    approx s ≤ approx o + (diff s o : ℝ) * (epsilon + 2 * eta) + 2 * eta := by
  have hsclose := abs_le.mp (close s rfl)
  have hoclose := abs_le.mp (close o hc)
  have hlocal : PlacementLocalBound h b ps s (epsilon + 2 * eta) := by
    intro a ha hd
    have haclose := abs_le.mp (close a ha)
    have hlocal' := hl a ha hd
    linarith
  have hg := placement_global_gap h b hb ps hp s (epsilon + 2 * eta) hlocal o hc
  linarith

end UltrametricPAM
