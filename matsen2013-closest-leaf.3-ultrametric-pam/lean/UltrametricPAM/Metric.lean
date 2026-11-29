import UltrametricPAM.Exchange
import Mathlib.Tactic.Ring

noncomputable section

namespace UltrametricPAM

/-- A leaf position, independent of the names of taxa. -/
@[reducible] def Leaf : Shape → Type
  | .leaf => Unit
  | .node l r => Leaf l ⊕ Leaf r

@[reducible] def Heights : Shape → Type
  | .leaf => Unit
  | .node l r => ℝ × Heights l × Heights r

/-- Nonnegative, nondecreasing heights on every path toward the root. -/
def HeightBound : {t : Shape} → Heights t → ℝ → Prop
  | .leaf, _, b => 0 ≤ b
  | .node _ _, h, b => h.1 ≤ b ∧ HeightBound h.2.1 h.1 ∧ HeightBound h.2.2 h.1

def selected : {t : Shape} → Selection t → Leaf t → Bool
  | .leaf, s, _ => s
  | .node _ _, s, .inl i => selected s.1 i
  | .node _ _, s, .inr i => selected s.2 i

/-- The height of the least common ancestor, the usual dendrogram distance. -/
def leafDistance : {t : Shape} → Heights t → Leaf t → Leaf t → ℝ
  | .leaf, _, _, _ => 0
  | .node _ _, h, .inl i, .inl j => leafDistance h.2.1 i j
  | .node _ _, h, .inr i, .inr j => leafDistance h.2.2 i j
  | .node _ _, h, .inl _, .inr _ => h.1
  | .node _ _, h, .inr _, .inl _ => h.1

/-- Sum of a function over all leaves, implemented structurally. -/
def leafSum : {t : Shape} → (Leaf t → ℝ) → ℝ
  | .leaf, f => f ()
  | .node _ _, f => leafSum (fun i => f (.inl i)) + leafSum (fun i => f (.inr i))

/-- The minimum distance to a selected leaf; `b` is the value for an empty selection. -/
def nearest : {t : Shape} → Heights t → Selection t → Leaf t → ℝ → ℝ
  | .leaf, _, s, _, b => if (s : Bool) then 0 else b
  | .node _ _, h, s, i, b =>
      if count s = 0 then b else
        match i with
        | .inl j => nearest h.2.1 s.1 j h.1
        | .inr j => nearest h.2.2 s.2 j h.1

/-- The weighted (unnormalized) average distance to a closest leaf. -/
def adcl {t : Shape} (h : Heights t) (m : Leaf t → ℝ) (s : Selection t) (b : ℝ) : ℝ :=
  leafSum (fun i => m i * nearest h s i b)

/-- Weights of the laminar hit-coverage representation. -/
def coverageWeights : {t : Shape} → Heights t → (Leaf t → ℝ) → ℝ → Weights t
  | .leaf, _, m, b => b * m ()
  | .node _ _, h, m, b =>
      ((b - h.1) * leafSum m,
       coverageWeights h.2.1 (fun i => m (.inl i)) h.1,
       coverageWeights h.2.2 (fun i => m (.inr i)) h.1)

def CostLocalBound {t : Shape} (h : Heights t) (m : Leaf t → ℝ)
    (s : Selection t) (b epsilon : ℝ) : Prop :=
  ∀ s', count s' = count s → diff s s' = 1 → adcl h m s b ≤ adcl h m s' b + epsilon

theorem selected_count_pos {t : Shape} (s : Selection t) (i : Leaf t)
    (hi : selected s i = true) : 0 < count s := by
  induction t with
  | leaf => cases s <;> simp_all [selected, count]
  | node l r il ir =>
    cases i with
    | inl i => have := il s.1 i hi; simp only [count]; omega
    | inr i => have := ir s.2 i hi; simp only [count]; omega

theorem exists_selected {t : Shape} (s : Selection t) (hs : 0 < count s) :
    ∃ i, selected s i = true := by
  induction t with
  | leaf => cases s <;> simp_all [count, selected]
  | node l r il ir =>
    by_cases hl : 0 < count s.1
    · obtain ⟨i,hi⟩ := il s.1 hl
      exact ⟨.inl i,hi⟩
    · have hr : 0 < count s.2 := by simp only [count] at hs; omega
      obtain ⟨i,hi⟩ := ir s.2 hr
      exact ⟨.inr i,hi⟩

theorem heightBound_nonneg {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b) :
    0 ≤ b := by
  induction t generalizing b with
  | leaf => exact hb
  | node l r il ir => exact (il _ _ hb.2.1).trans hb.1

theorem leafDistance_le_bound {t : Shape} (h : Heights t) (b : ℝ)
    (hb : HeightBound h b) (i j : Leaf t) : leafDistance h i j ≤ b := by
  induction t generalizing b with
  | leaf => exact hb
  | node l r il ir =>
    cases i <;> cases j
    · exact (il _ _ hb.2.1 _ _).trans hb.1
    · exact hb.1
    · exact hb.1
    · exact (ir _ _ hb.2.2 _ _).trans hb.1

theorem leafDistance_self {t : Shape} (h : Heights t) (i : Leaf t) :
    leafDistance h i i = 0 := by
  induction t with
  | leaf => rfl
  | node l r il ir => cases i with
    | inl i => exact il _ i
    | inr i => exact ir _ i

theorem leafDistance_nonneg {t : Shape} (h : Heights t) (b : ℝ)
    (hb : HeightBound h b) (i j : Leaf t) : 0 ≤ leafDistance h i j := by
  induction t generalizing b with
  | leaf => simp [leafDistance]
  | node l r il ir =>
    cases i <;> cases j
    · exact il _ _ hb.2.1 _ _
    · exact heightBound_nonneg h.2.1 h.1 hb.2.1
    · exact heightBound_nonneg h.2.1 h.1 hb.2.1
    · exact ir _ _ hb.2.2 _ _

theorem leafDistance_symm {t : Shape} (h : Heights t) (i j : Leaf t) :
    leafDistance h i j = leafDistance h j i := by
  induction t with
  | leaf => rfl
  | node l r il ir =>
    cases i <;> cases j
    · exact il _ _ _
    · rfl
    · rfl
    · exact ir _ _ _

theorem leafDistance_ultra {t : Shape} (h : Heights t) (b : ℝ)
    (hb : HeightBound h b) (i j k : Leaf t) :
    leafDistance h i k ≤ max (leafDistance h i j) (leafDistance h j k) := by
  induction t generalizing b with
  | leaf => simp [leafDistance]
  | node l r il ir =>
    cases i <;> cases j <;> cases k
    · exact il _ _ hb.2.1 _ _ _
    · exact le_max_right _ _
    · simpa [leafDistance] using leafDistance_le_bound h.2.1 h.1 hb.2.1 _ _
    · exact le_max_left _ _
    · exact le_max_left _ _
    · simpa [leafDistance] using leafDistance_le_bound h.2.2 h.1 hb.2.2 _ _
    · exact le_max_right _ _
    · exact ir _ _ hb.2.2 _ _ _

theorem nearest_empty {t : Shape} (h : Heights t) (s : Selection t)
    (hs : count s = 0) (i : Leaf t) (b : ℝ) : nearest h s i b = b := by
  cases t with
  | leaf => cases s <;> simp_all [count, nearest]
  | node l r => simp [nearest, hs]

theorem nearest_le_bound {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (s : Selection t) (i : Leaf t) : nearest h s i b ≤ b := by
  induction t generalizing b with
  | leaf => cases s <;> simp_all [nearest, HeightBound]
  | node l r il ir =>
    by_cases hs : count s = 0
    · simp [nearest,hs]
    · cases i with
      | inl i => simpa [nearest, hs] using (il _ _ hb.2.1 s.1 i).trans hb.1
      | inr i => simpa [nearest, hs] using (ir _ _ hb.2.2 s.2 i).trans hb.1

theorem nearest_le_selected {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (s : Selection t) (i j : Leaf t) (hj : selected s j = true) :
    nearest h s i b ≤ leafDistance h i j := by
  induction t generalizing b with
  | leaf => cases s <;> simp_all [selected, nearest, leafDistance]
  | node l r il ir =>
    have hne : count s ≠ 0 := Nat.ne_of_gt (selected_count_pos s j hj)
    cases i with
    | inl i => cases j with
      | inl j => simpa [nearest, hne, leafDistance] using il _ _ hb.2.1 s.1 i j hj
      | inr j => simpa [nearest, hne, leafDistance] using nearest_le_bound h.2.1 h.1 hb.2.1 s.1 i
    | inr i => cases j with
      | inl j => simpa [nearest, hne, leafDistance] using nearest_le_bound h.2.2 h.1 hb.2.2 s.2 i
      | inr j => simpa [nearest, hne, leafDistance] using ir _ _ hb.2.2 s.2 i j hj

theorem nearest_attained {t : Shape} (h : Heights t) (b : ℝ) (s : Selection t)
    (hs : 0 < count s) (i : Leaf t) :
    ∃ j, selected s j = true ∧ nearest h s i b = leafDistance h i j := by
  induction t generalizing b with
  | leaf => cases s <;> simp_all [count, selected, nearest, leafDistance]
  | node l r il ir =>
    have hne : count s ≠ 0 := Nat.ne_of_gt hs
    cases i with
    | inl i =>
      by_cases hl : 0 < count s.1
      · obtain ⟨j,hj,heq⟩ := il h.2.1 h.1 s.1 hl i
        exact ⟨.inl j,hj,by simpa [nearest,hne,leafDistance] using heq⟩
      · have hr : 0 < count s.2 := by simp only [count] at hs; omega
        obtain ⟨j,hj⟩ := exists_selected s.2 hr
        exact ⟨.inr j,hj,by simp [nearest,hne,leafDistance, nearest_empty h.2.1 s.1 (by omega) i h.1]⟩
    | inr i =>
      by_cases hr : 0 < count s.2
      · obtain ⟨j,hj,heq⟩ := ir h.2.2 h.1 s.2 hr i
        exact ⟨.inr j,hj,by simpa [nearest,hne,leafDistance] using heq⟩
      · have hl : 0 < count s.1 := by simp only [count] at hs; omega
        obtain ⟨j,hj⟩ := exists_selected s.1 hl
        exact ⟨.inl j,hj,by simp [nearest,hne,leafDistance, nearest_empty h.2.2 s.2 (by omega) i h.1]⟩

/-- The recursive nearest-distance routine is exactly a minimum over selected leaves. -/
theorem nearest_spec {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (s : Selection t) (hs : 0 < count s) (i : Leaf t) :
    (∃ j, selected s j = true ∧ nearest h s i b = leafDistance h i j) ∧
    (∀ j, selected s j = true → nearest h s i b ≤ leafDistance h i j) :=
  ⟨nearest_attained h b s hs i, fun j hj => nearest_le_selected h b hb s i j hj⟩

theorem leafSum_nonneg {t : Shape} (m : Leaf t → ℝ) (hm : ∀ i, 0 ≤ m i) :
    0 ≤ leafSum m := by
  induction t with
  | leaf => exact hm ()
  | node l r il ir => exact add_nonneg (il _ (fun i => hm (.inl i))) (ir _ (fun i => hm (.inr i)))

theorem leafSum_mul_const {t : Shape} (m : Leaf t → ℝ) (b : ℝ) :
    leafSum (fun i => m i * b) = b * leafSum m := by
  induction t with
  | leaf => simp [leafSum, mul_comm]
  | node l r il ir => simp only [leafSum, il, ir]; ring

theorem adcl_empty {t : Shape} (h : Heights t) (m : Leaf t → ℝ)
    (s : Selection t) (hs : count s = 0) (b : ℝ) : adcl h m s b = b * leafSum m := by
  simp only [adcl, nearest_empty h s hs]
  exact leafSum_mul_const m b

theorem adcl_node {l r : Shape} (h : Heights (.node l r)) (m : Leaf (.node l r) → ℝ)
    (s : Selection (.node l r)) (b : ℝ) :
    adcl h m s b = if count s = 0 then b * leafSum m else
      adcl h.2.1 (fun i => m (.inl i)) s.1 h.1 +
      adcl h.2.2 (fun i => m (.inr i)) s.2 h.1 := by
  by_cases hs : count s = 0
  · simp [hs, adcl_empty h m s hs b]
  · simp [adcl, leafSum, nearest, hs]

theorem coverage_nonnegative {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (m : Leaf t → ℝ) (hm : ∀ i, 0 ≤ m i) : Nonnegative (coverageWeights h m b) := by
  induction t generalizing b with
  | leaf => exact mul_nonneg hb (hm ())
  | node l r il ir =>
    exact ⟨mul_nonneg (sub_nonneg.mpr hb.1) (leafSum_nonneg m hm),
      il _ _ hb.2.1 _ (fun i => hm (.inl i)),
      ir _ _ hb.2.2 _ (fun i => hm (.inr i))⟩

/-- Exact bridge from actual nearest-leaf costs to a laminar hit valuation. -/
theorem coverage_identity {t : Shape} (h : Heights t) (m : Leaf t → ℝ)
    (s : Selection t) (b : ℝ) :
    value (coverageWeights h m b) s = b * leafSum m - adcl h m s b := by
  induction t generalizing b with
  | leaf => cases s <;> simp [value, coverageWeights, count, bonus, leafSum, adcl, nearest] <;> ring
  | node l r il ir =>
    rw [adcl_node]
    simp only [value, coverageWeights, il, ir, bonus]
    split_ifs with hs
    · have hl : count s.1 = 0 := by simp only [count] at hs; omega
      have hr : count s.2 = 0 := by simp only [count] at hs; omega
      rw [adcl_empty _ _ _ hl, adcl_empty _ _ _ hr]
      ring
    · simp only [leafSum]
      ring

/-- A one-swap stopping certificate bounds the entire global suboptimality gap. -/
theorem adcl_global_gap {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (m : Leaf t → ℝ) (hm : ∀ i, 0 ≤ m i) (s : Selection t) (epsilon : ℝ)
    (hl : CostLocalBound h m s b epsilon) (o : Selection t) (hc : count o = count s) :
    adcl h m s b ≤ adcl h m o b + (diff s o : ℝ) * epsilon := by
  have hv : LocalBound (coverageWeights h m b) s epsilon := by
    intro s' hc' hd
    have hh := hl s' hc' hd
    simp only [coverage_identity]
    linarith
  have hh := local_global_gap (coverageWeights h m b)
    (coverage_nonnegative h b hb m hm) s epsilon hv o hc
  simp only [coverage_identity] at hh
  linarith

theorem adcl_local_is_global {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (m : Leaf t → ℝ) (hm : ∀ i, 0 ≤ m i) (s : Selection t)
    (hl : CostLocalBound h m s b 0) (o : Selection t) (hc : count o = count s) :
    adcl h m s b ≤ adcl h m o b := by
  simpa using adcl_global_gap h b hb m hm s 0 hl o hc

theorem adcl_global_gap_card {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (m : Leaf t → ℝ) (hm : ∀ i, 0 ≤ m i) (s : Selection t) (epsilon : ℝ)
    (hepsilon : 0 ≤ epsilon) (hl : CostLocalBound h m s b epsilon)
    (o : Selection t) (hc : count o = count s) :
    adcl h m s b ≤ adcl h m o b + (count s : ℝ) * epsilon := by
  have hd : (diff s o : ℝ) ≤ (count s : ℝ) := by exact_mod_cast diff_le_count s o
  have hg := adcl_global_gap h b hb m hm s epsilon hl o hc
  have hm' := mul_le_mul_of_nonneg_right hd hepsilon
  linarith

/-- A uniform error guarantee for objective evaluations propagates to the global certificate. -/
theorem perturbed_global_gap {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (m : Leaf t → ℝ) (hm : ∀ i, 0 ≤ m i) (s : Selection t)
    (approx : Selection t → ℝ) (epsilon eta : ℝ)
    (close : ∀ a, count a = count s → |approx a - adcl h m a b| ≤ eta)
    (hl : ∀ a, count a = count s → diff s a = 1 → approx s ≤ approx a + epsilon)
    (o : Selection t) (hc : count o = count s) :
    approx s ≤ approx o + (diff s o : ℝ) * (epsilon + 2 * eta) + 2 * eta := by
  have hsclose := abs_le.mp (close s rfl)
  have hoclose := abs_le.mp (close o hc)
  have hlocal : CostLocalBound h m s b (epsilon + 2 * eta) := by
    intro a ha hd
    have haclose := abs_le.mp (close a ha)
    have hlocal' := hl a ha hd
    linarith
  have hg := adcl_global_gap h b hb m hm s (epsilon + 2 * eta) hlocal o hc
  linarith

end UltrametricPAM
