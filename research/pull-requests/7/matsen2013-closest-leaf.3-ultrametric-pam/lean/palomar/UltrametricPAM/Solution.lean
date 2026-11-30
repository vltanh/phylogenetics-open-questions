import UltrametricPAM.Placements

/-! Exact restatements of the independent Challenge, proved from the library. -/

namespace UltrametricPAMChallenge
open UltrametricPAM

theorem adcl_global_gap {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (m : Leaf t → ℝ) (hm : ∀ i, 0 ≤ m i) (s : Selection t) (epsilon : ℝ)
    (hl : CostLocalBound h m s b epsilon) (o : Selection t) (hc : count o = count s) :
    adcl h m s b ≤ adcl h m o b + (diff s o : ℝ) * epsilon := by
  exact UltrametricPAM.adcl_global_gap h b hb m hm s epsilon hl o hc

theorem adcl_local_is_global {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (m : Leaf t → ℝ) (hm : ∀ i, 0 ≤ m i) (s : Selection t)
    (hl : CostLocalBound h m s b 0) (o : Selection t) (hc : count o = count s) :
    adcl h m s b ≤ adcl h m o b := by
  exact UltrametricPAM.adcl_local_is_global h b hb m hm s hl o hc

theorem adcl_global_gap_card {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (m : Leaf t → ℝ) (hm : ∀ i, 0 ≤ m i) (s : Selection t) (epsilon : ℝ)
    (hepsilon : 0 ≤ epsilon) (hl : CostLocalBound h m s b epsilon)
    (o : Selection t) (hc : count o = count s) :
    adcl h m s b ≤ adcl h m o b + (count s : ℝ) * epsilon := by
  exact UltrametricPAM.adcl_global_gap_card h b hb m hm s epsilon hepsilon hl o hc

theorem nearest_spec {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (s : Selection t) (hs : 0 < count s) (i : Leaf t) :
    (∃ j, selected s j = true ∧ nearest h s i b = leafDistance h i j) ∧
    (∀ j, selected s j = true → nearest h s i b ≤ leafDistance h i j) := by
  exact UltrametricPAM.nearest_spec h b hb s hs i

theorem coverage_identity {t : Shape} (h : Heights t) (m : Leaf t → ℝ)
    (s : Selection t) (b : ℝ) :
    value (coverageWeights h m b) s = b * leafSum m - adcl h m s b := by
  exact UltrametricPAM.coverage_identity h m s b

theorem coverage_nonnegative {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (m : Leaf t → ℝ) (hm : ∀ i, 0 ≤ m i) : Nonnegative (coverageWeights h m b) := by
  exact UltrametricPAM.coverage_nonnegative h b hb m hm

theorem surplus_transfer {t : Shape} (w : Weights t) (hw : Nonnegative w)
    (s o : Selection t) (hlt : count o < count s) :
    ∃ s' o', Transfer s o s' o' ∧ value w s + value w o ≤ value w s' + value w o' := by
  exact UltrametricPAM.surplus_transfer w hw s o hlt

theorem balanced_exchange {t : Shape} (w : Weights t) (hw : Nonnegative w)
    (s o : Selection t) (hc : count s = count o) (hd : 0 < diff s o) :
    ∃ s' o', Exchange s o s' o' ∧ value w s + value w o ≤ value w s' + value w o' := by
  exact UltrametricPAM.balanced_exchange w hw s o hc hd

theorem local_global_gap {t : Shape} (w : Weights t) (hw : Nonnegative w)
    (s : Selection t) (epsilon : ℝ) (hl : LocalBound w s epsilon)
    (o : Selection t) (hc : count o = count s) :
    value w o ≤ value w s + (diff s o : ℝ) * epsilon := by
  exact UltrametricPAM.local_global_gap w hw s epsilon hl o hc

theorem perturbed_global_gap {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (m : Leaf t → ℝ) (hm : ∀ i, 0 ≤ m i) (s : Selection t)
    (approx : Selection t → ℝ) (epsilon eta : ℝ)
    (close : ∀ a, count a = count s → |approx a - adcl h m a b| ≤ eta)
    (hl : ∀ a, count a = count s → diff s a = 1 → approx s ≤ approx a + epsilon)
    (o : Selection t) (hc : count o = count s) :
    approx s ≤ approx o + (diff s o : ℝ) * (epsilon + 2 * eta) + 2 * eta := by
  exact UltrametricPAM.perturbed_global_gap h b hb m hm s approx epsilon eta close hl o hc

theorem leafDistance_ultra {t : Shape} (h : Heights t) (b : ℝ)
    (hb : HeightBound h b) (i j k : Leaf t) :
    leafDistance h i k ≤ max (leafDistance h i j) (leafDistance h j k) := by
  exact UltrametricPAM.leafDistance_ultra h b hb i j k

theorem leafDistance_clip {t : Shape} (h : Heights t) (r : ℝ) (hr : 0 ≤ r)
    (a j : Leaf t) : leafDistance (clipHeights h r) a j = max (leafDistance h a j-r) 0 := by
  exact UltrametricPAM.leafDistance_clip h r hr a j

theorem placementDistance_eq_clip {t : Shape} (h : Heights t) (r : ℝ) (hr : 0 ≤ r)
    (a j : Leaf t) : placementDistance h r a j = leafDistance (clipHeights h r) a j + r/2 := by
  exact UltrametricPAM.placementDistance_eq_clip h r hr a j

theorem placementDistance_anchor_invariant {t : Shape} (h : Heights t) (b : ℝ)
    (hb : HeightBound h b) (r : ℝ) (a a' j : Leaf t) (ha : leafDistance h a a' ≤ r) :
    placementDistance h r a j = placementDistance h r a' j := by
  exact UltrametricPAM.placementDistance_anchor_invariant h b hb r a a' j ha

theorem placementNearest_spec {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (r : ℝ) (hr : 0 ≤ r) (s : Selection t) (hs : 0 < count s) (a : Leaf t) :
    (∃ j, selected s j = true ∧ placementNearest h r s a b = placementDistance h r a j) ∧
    (∀ j, selected s j = true → placementNearest h r s a b ≤ placementDistance h r a j) := by
  exact UltrametricPAM.placementNearest_spec h b hb r hr s hs a

theorem layerCost_eq_minima {t : Shape} (h : Heights t) (b : ℝ) (p : Layer t)
    (s : Selection t) :
    layerCost h b p s = leafSum (fun a => p.2 a * placementNearest h p.1 s a b) := by
  exact UltrametricPAM.layerCost_eq_minima h b p s

theorem placementWeights_nonnegative {t : Shape} (h : Heights t) (b : ℝ)
    (hb : HeightBound h b) (ps : List (Layer t)) (hp : ∀ p ∈ ps, ValidLayer p) :
    Nonnegative (placementWeights h b ps) := by
  exact UltrametricPAM.placementWeights_nonnegative h b hb ps hp

theorem placement_coverage_identity {t : Shape} (h : Heights t) (b : ℝ)
    (ps : List (Layer t)) (s : Selection t) :
    value (placementWeights h b ps) s = placementBaseline b ps - placementCost h b ps s := by
  exact UltrametricPAM.placement_coverage_identity h b ps s

theorem placement_global_gap {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (ps : List (Layer t)) (hp : ∀ p ∈ ps, ValidLayer p) (s : Selection t) (epsilon : ℝ)
    (hl : PlacementLocalBound h b ps s epsilon) (o : Selection t) (hc : count o = count s) :
    placementCost h b ps s ≤ placementCost h b ps o + (diff s o : ℝ) * epsilon := by
  exact UltrametricPAM.placement_global_gap h b hb ps hp s epsilon hl o hc

theorem placement_local_is_global {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (ps : List (Layer t)) (hp : ∀ p ∈ ps, ValidLayer p) (s : Selection t)
    (hl : PlacementLocalBound h b ps s 0) (o : Selection t) (hc : count o = count s) :
    placementCost h b ps s ≤ placementCost h b ps o := by
  exact UltrametricPAM.placement_local_is_global h b hb ps hp s hl o hc

theorem placement_global_gap_card {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (ps : List (Layer t)) (hp : ∀ p ∈ ps, ValidLayer p) (s : Selection t) (epsilon : ℝ)
    (hepsilon : 0 ≤ epsilon) (hl : PlacementLocalBound h b ps s epsilon)
    (o : Selection t) (hc : count o = count s) :
    placementCost h b ps s ≤ placementCost h b ps o + (count s : ℝ) * epsilon := by
  exact UltrametricPAM.placement_global_gap_card h b hb ps hp s epsilon hepsilon hl o hc

theorem placement_perturbed_global_gap {t : Shape} (h : Heights t) (b : ℝ)
    (hb : HeightBound h b) (ps : List (Layer t)) (hp : ∀ p ∈ ps, ValidLayer p)
    (s : Selection t) (approx : Selection t → ℝ) (epsilon eta : ℝ)
    (close : ∀ a, count a = count s → |approx a - placementCost h b ps a| ≤ eta)
    (hl : ∀ a, count a = count s → diff s a = 1 → approx s ≤ approx a + epsilon)
    (o : Selection t) (hc : count o = count s) :
    approx s ≤ approx o + (diff s o : ℝ) * (epsilon + 2 * eta) + 2 * eta := by
  exact UltrametricPAM.placement_perturbed_global_gap h b hb ps hp s approx epsilon eta close hl o hc

end UltrametricPAMChallenge
