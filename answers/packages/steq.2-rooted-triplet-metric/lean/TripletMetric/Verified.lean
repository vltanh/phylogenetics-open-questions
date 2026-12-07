module

public import TripletMetric.Defs
import all TripletMetric.Defs

public noncomputable section

namespace TripletMetric

variable {X : Type}

private theorem baseline_le_concordant (M : CoalescentDepths X) (x y : X) :
    (1 / 3 : ℝ) ≤ 1 - (2 / 3 : ℝ) * Real.exp (-M.height x y) := by
  have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (M.nonnegative x y))
  linarith

private theorem support_upper (M : CoalescentDepths X) {x y z : X}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    M.support x y z ≤ 1 - (2 / 3 : ℝ) * Real.exp (-M.height x y) := by
  rw [M.tripletFormula x y z hxy hxz hyz]
  split
  · have h := Real.exp_le_exp.mpr
      (show -M.height x y ≤ M.height x z - M.height x y by linarith [M.nonnegative x z])
    linarith
  · rename_i nh
    have h := Real.exp_le_one_iff.mpr (sub_nonpos.mpr (le_of_not_gt nh))
    exact (show (1 / 3 : ℝ) * _ ≤ 1 / 3 by linarith).trans (baseline_le_concordant M x y)

private theorem witness_upper [DecidableEq X] (M : CoalescentDepths X)
    {x y : X} (hxy : x ≠ y) (z : X) :
    witness M.support x y z ≤ 1 - (2 / 3 : ℝ) * Real.exp (-M.height x y) := by
  by_cases hz : x = z ∨ y = z
  · simpa only [witness, ite_eq_left hz] using baseline_le_concordant M x y
  · rcases not_or.mp hz with ⟨hxz, hyz⟩
    simpa only [witness, ite_eq_right hz] using support_upper M hxy hxz hyz

private theorem witness_at_zero [DecidableEq X] (M : CoalescentDepths X)
    {x y z : X} (ne₁ : x ≠ y) (hxy : 0 < M.height x y) (hxz : M.height x z = 0) :
    witness M.support x y z = 1 - (2 / 3 : ℝ) * Real.exp (-M.height x y) := by
  have hz : M.height z y ≤ 0 := by
    have h := M.threePoint x z y
    rw [hxz] at h
    exact (min_le_iff.mp h).resolve_left (not_le.mpr hxy)
  have hyz : M.height y z = 0 := by
    rw [M.symmetric y z]
    exact le_antisymm hz (M.nonnegative z y)
  have ne₂ : x ≠ z := by
    intro h
    have bound := M.threePoint x x y
    rw [min_self] at bound
    have zero : M.height x x = 0 := by simpa [← h] using hxz
    linarith
  have ne₃ : y ≠ z := by
    intro h
    exact hxy.ne' (by simpa [← h] using hxz)
  have dom : max (M.height x z) (M.height y z) < M.height x y := by
    simp only [hxz, hyz, max_self]
    exact hxy
  rw [witness, ite_eq_right (not_or.mpr ⟨ne₂, ne₃⟩),
      M.tripletFormula x y z ne₁ ne₂ ne₃, ite_eq_left dom, hxz, zero_sub]

private theorem anchored_maximum [DecidableEq X] (M : CoalescentDepths X)
    {a b x y : X} (hopposite : M.height a b = 0) (hxy : x ≠ y) :
    max (1 / 3 : ℝ) (max (witness M.support x y a) (witness M.support x y b)) =
      1 - (2 / 3 : ℝ) * Real.exp (-M.height x y) := by
  apply le_antisymm
  · exact max_le (baseline_le_concordant M x y) (max_le (witness_upper M hxy a)
      (witness_upper M hxy b))
  · rcases (M.nonnegative x y).eq_or_lt with hz | hp
    · have hfloor : (1 - (2 / 3 : ℝ) * Real.exp (-M.height x y)) = 1 / 3 := by
        rw [← hz, neg_zero, Real.exp_zero]
        norm_num
      rw [hfloor]
      exact le_max_left _ _
    · have root := M.threePoint a b x
      rw [hopposite, M.symmetric a x, M.symmetric b x] at root
      rcases min_le_iff.mp root with ha | hb
      · rw [← witness_at_zero M hxy hp (le_antisymm ha (M.nonnegative x a))]
        exact (le_max_left _ _).trans (le_max_right _ _)
      · rw [← witness_at_zero M hxy hp (le_antisymm hb (M.nonnegative x b))]
        exact (le_max_right _ _).trans (le_max_right _ _)

/-- Two opposite-root anchors realize the population exponential distance. -/
theorem opposite_anchors_recover_depth [DecidableEq X] (M : CoalescentDepths X)
    {a b x y : X} (_hab : a ≠ b) (hopposite : M.height a b = 0) (hxy : x ≠ y) :
    twoAnchorDistance M.support a b x y = Real.exp (-M.height x y) := by
  rw [twoAnchorDistance, ite_eq_right hxy, anchored_maximum M hopposite hxy]
  ring

/-- Every possible third-leaf witness is bounded by the two-anchor maximum. -/
theorem all_witnesses_bounded_by_anchors [DecidableEq X] (M : CoalescentDepths X)
    {a b x y : X} (hopposite : M.height a b = 0) (hxy : x ≠ y) (z : X) :
    witness M.support x y z ≤
      max (1 / 3 : ℝ) (max (witness M.support x y a) (witness M.support x y b)) := by
  rw [anchored_maximum M hopposite hxy]
  exact witness_upper M hxy z

private theorem strict_support_order (M : CoalescentDepths X)
    {a x y : X} (hax : a ≠ x) (hay : a ≠ y) (hxy : x ≠ y)
    (hd : M.height a y < M.height a x) :
    M.support a y x < M.support a x y := by
  have tri := M.threePoint a y x
  rw [M.symmetric y x] at tri
  have hcx : M.height x y ≤ M.height a y := (min_le_iff.mp tri).resolve_left (not_le.mpr hd)
  have dom : max (M.height a y) (M.height x y) < M.height a x :=
    max_lt hd (hcx.trans_lt hd)
  have recess : ¬ max (M.height a x) (M.height y x) < M.height a y :=
    not_lt.mpr (hd.le.trans (le_max_left _ _))
  rw [M.tripletFormula a x y hax hay hxy, M.tripletFormula a y x hay hax hxy.symm,
      ite_eq_left dom, ite_eq_right recess]
  have low := Real.exp_le_one_iff.mpr (sub_nonpos.mpr (le_of_not_gt recess))
  have high := Real.exp_lt_one_iff.mpr (sub_neg.mpr hd)
  linarith

/-- The two anchored orientations order the depths to the anchor, including ties. -/
theorem anchor_comparison_orders_depth (M : CoalescentDepths X)
    {a x y : X} (hax : a ≠ x) (hay : a ≠ y) (hxy : x ≠ y) :
    M.support a x y > M.support a y x ↔ M.height a x > M.height a y := by
  rcases lt_trichotomy (M.height a y) (M.height a x) with h | h | h
  · exact iff_of_true (strict_support_order M hax hay hxy h) h
  · rw [M.tripletFormula a x y hax hay hxy, M.tripletFormula a y x hay hax hxy.symm,
      h, M.symmetric y x, ite_eq_right (not_lt.mpr (le_max_left _ _))]
    simp
  · exact iff_of_false (not_lt.mpr (strict_support_order M hay hax hxy.symm h).le)
      (not_lt.mpr h.le)

/-- Retain the taxon with the smaller depth to the first anchor. -/
def keepShallower (M : CoalescentDepths X) (a x y : X) : X :=
  if M.support a x y > M.support a y x then y else x

def selectAnchor (M : CoalescentDepths X) (a first : X) (others : List X) : X :=
  others.foldl (keepShallower M a) first

private theorem keepShallower_mem (M : CoalescentDepths X) (a x y : X) :
    keepShallower M a x y ∈ [x, y] := by
  unfold keepShallower
  split <;> simp

private theorem keepShallower_depth (M : CoalescentDepths X) {a x y : X}
    (hax : a ≠ x) (hay : a ≠ y) :
    M.height a (keepShallower M a x y) = min (M.height a x) (M.height a y) := by
  by_cases hxy : x = y
  · subst y
    simp [keepShallower]
  · have order := anchor_comparison_orders_depth M hax hay hxy
    by_cases hd : M.height a y < M.height a x
    · rw [keepShallower, ite_eq_left (order.mpr hd), min_eq_right hd.le]
    · rw [keepShallower, ite_eq_right (fun ht => hd (order.mp ht)), min_eq_left (le_of_not_gt hd)]

private theorem selectAnchor_min (M : CoalescentDepths X) (a first : X)
    (others : List X) (hfirst : a ≠ first) (hothers : ∀ v ∈ others, a ≠ v) :
    ∀ v ∈ first :: others, M.height a (selectAnchor M a first others) ≤ M.height a v := by
  induction others generalizing first with
  | nil =>
    intro v h
    rw [List.mem_singleton.mp h]
    exact le_rfl
  | cons y ys ih =>
    let next := keepShallower M a first y
    have hay : a ≠ y := hothers y (by simp)
    have hn : a ≠ next := by
      intro eq
      have hm := keepShallower_mem M a first y
      change next ∈ [first, y] at hm
      rw [← eq] at hm
      simp [hfirst, hay] at hm
    have hys : ∀ v ∈ ys, a ≠ v := fun v hv => hothers v (by simp [hv])
    have hd : M.height a next = min (M.height a first) (M.height a y) :=
      keepShallower_depth M hfirst hay
    intro v hv
    change M.height a (selectAnchor M a next ys) ≤ M.height a v
    have hnext := ih next hn hys next (by simp)
    rw [hd] at hnext
    rcases List.mem_cons.mp hv with hv | hv
    · subst v
      exact hnext.trans (min_le_left _ _)
    · rcases List.mem_cons.mp hv with hv | hv
      · subst v
        exact hnext.trans (min_le_right _ _)
      · exact ih next hn hys v (List.mem_cons_of_mem _ hv)

/-- If the candidates meet the other root side, the tournament returns an opposite anchor. -/
theorem tournament_finds_opposite_root (M : CoalescentDepths X) (a first : X)
    (others : List X) (hfirst : a ≠ first) (hothers : ∀ v ∈ others, a ≠ v)
    (hopposite : ∃ v ∈ first :: others, M.height a v = 0) :
    M.height a (selectAnchor M a first others) = 0 := by
  obtain ⟨v, hv, hroot⟩ := hopposite
  have h := selectAnchor_min M a first others hfirst hothers v hv
  exact le_antisymm (h.trans_eq hroot) (M.nonnegative _ _)

/-- The population distances satisfy the strong triangle inequality. -/
theorem anchored_distance_ultrametric [DecidableEq X] (M : CoalescentDepths X)
    {a b : X} (hab : a ≠ b) (hopposite : M.height a b = 0) (x y z : X) :
    twoAnchorDistance M.support a b x y ≤
      max (twoAnchorDistance M.support a b x z) (twoAnchorDistance M.support a b y z) := by
  by_cases hxy : x = y
  · subst y
    by_cases hxz : x = z
    · subst z
      simp [twoAnchorDistance]
    · rw [opposite_anchors_recover_depth M hab hopposite hxz, max_self]
      simp [twoAnchorDistance, Real.exp_nonneg]
  · by_cases hxz : x = z
    · subst z
      rw [opposite_anchors_recover_depth M hab hopposite hxy,
          opposite_anchors_recover_depth M hab hopposite (Ne.symm hxy), M.symmetric y x]
      exact le_max_right _ _
    · by_cases hyz : y = z
      · subst z
        exact le_max_left _ _
      · rw [opposite_anchors_recover_depth M hab hopposite hxy,
            opposite_anchors_recover_depth M hab hopposite hxz,
            opposite_anchors_recover_depth M hab hopposite hyz]
        rcases min_le_iff.mp (M.threePoint x y z) with h | h
        · exact (Real.exp_le_exp.mpr (neg_le_neg h)).trans (le_max_left _ _)
        · exact (Real.exp_le_exp.mpr (neg_le_neg h)).trans (le_max_right _ _)

/-- The anchored distance is symmetric and vanishes only on the diagonal. -/
theorem anchored_distance_separation_and_symmetry [DecidableEq X] (M : CoalescentDepths X)
    {a b : X} (hab : a ≠ b) (hopposite : M.height a b = 0) (x y : X) :
    (twoAnchorDistance M.support a b x y = 0 ↔ x = y) ∧
    0 ≤ twoAnchorDistance M.support a b x y ∧
    twoAnchorDistance M.support a b x y = twoAnchorDistance M.support a b y x := by
  by_cases hxy : x = y
  · subst y
    simp [twoAnchorDistance]
  · rw [opposite_anchors_recover_depth M hab hopposite hxy,
      opposite_anchors_recover_depth M hab hopposite (Ne.symm hxy), M.symmetric y x]
    simp [hxy, Real.exp_ne_zero, Real.exp_nonneg]

private theorem max_perturb {a b c d ε : ℝ} (ha : |a - c| ≤ ε) (hb : |b - d| ≤ ε) :
    |max a b - max c d| ≤ ε := by
  obtain ⟨hal, hau⟩ := abs_le.mp ha
  obtain ⟨hbl, hbu⟩ := abs_le.mp hb
  rw [abs_le]
  have hl : max c d ≤ max a b + ε :=
    max_le (by linarith [le_max_left a b]) (by linarith [le_max_right a b])
  have hu : max a b ≤ max c d + ε :=
    max_le (by linarith [le_max_left c d]) (by linarith [le_max_right c d])
  exact ⟨by linarith, by linarith⟩

/-- The anchored distance changes by at most three halves of the frequency error. -/
theorem frequency_perturbation_bound [DecidableEq X]
    (p q : X → X → X → ℝ) (a b x y : X) {ε : ℝ} (hε : 0 ≤ ε)
    (close : ∀ u v w, u ≠ v → u ≠ w → v ≠ w → |p u v w - q u v w| ≤ ε) :
    |twoAnchorDistance p a b x y - twoAnchorDistance q a b x y| ≤ (3 / 2 : ℝ) * ε := by
  by_cases hxy : x = y
  · simp [twoAnchorDistance, hxy, hε]
  have hw (z : X) : |witness p x y z - witness q x y z| ≤ ε := by
    by_cases hz : x = z ∨ y = z
    · simp [witness, hz, hε]
    · have ns := not_or.mp hz
      simpa only [witness, ite_eq_right hz] using close x y z hxy ns.1 ns.2
  let pmax := max (1 / 3 : ℝ) (max (witness p x y a) (witness p x y b))
  let qmax := max (1 / 3 : ℝ) (max (witness q x y a) (witness q x y b))
  have hb : |qmax - pmax| ≤ ε := by
    rw [abs_sub_comm]
    exact max_perturb (by simpa using hε) (max_perturb (hw a) (hw b))
  simp only [twoAnchorDistance, ite_eq_right hxy]
  change |(3 / 2 : ℝ) * (1 - pmax) - (3 / 2 : ℝ) * (1 - qmax)| ≤ _
  rw [show (3 / 2 : ℝ) * (1 - pmax) - (3 / 2 : ℝ) * (1 - qmax) =
    (3 / 2 : ℝ) * (qmax - pmax) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

/-- The parent-to-child internal length is recovered from the two exponential heights. -/
theorem log_height_difference (parentDepth childDepth : ℝ) :
    Real.log (Real.exp (-parentDepth)) - Real.log (Real.exp (-childDepth)) =
      childDepth - parentDepth := by
  simp only [Real.log_exp]
  ring

end TripletMetric
