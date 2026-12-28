module

public import QuartetErrors.Interval

@[expose] public section

namespace QuartetErrors

/-- Paper Theorem 4c: the sharp tree threshold is the gap between the two smallest CFs. -/
theorem tree_margin_sorted {q : Vec} (hq : Prob q)
    (h01 : q 1 ≤ q 0) (h12 : q 2 ≤ q 1) :
    treeMargin q = q 1 - q 2 := by
  have hs := hq.2
  unfold total at hs
  have ha : |q 1 - q 2| = q 1 - q 2 := abs_of_nonneg (sub_nonneg.mpr h12)
  have hb : |q 2 - q 0| = q 0 - q 2 := by
    rw [abs_of_nonpos (by linarith)]
    ring
  have hc : |q 0 - q 1| = q 0 - q 1 := abs_of_nonneg (sub_nonneg.mpr h01)
  unfold treeMargin
  rw [ha, hb, hc, max_eq_left (by linarith)]
  apply min_eq_left
  apply le_min
  · exact le_trans (by linarith) (le_max_left _ _)
  · exact le_trans (by linarith) (le_max_right _ _)

/-- Paper Theorem 4d: the cut threshold is the smaller adjacent sorted gap. -/
theorem cut_margin_sorted {q : Vec}
    (h01 : q 1 ≤ q 0) (h12 : q 2 ≤ q 1) :
    cutMargin q = min (q 0 - q 1) (q 1 - q 2) := by
  have ha : |q 1 - q 2| = q 1 - q 2 := abs_of_nonneg (sub_nonneg.mpr h12)
  have hb : |q 2 - q 0| = q 0 - q 2 := by
    rw [abs_of_nonpos (by linarith)]
    ring
  have hc : |q 0 - q 1| = q 0 - q 1 := abs_of_nonneg (sub_nonneg.mpr h01)
  unfold cutMargin
  have hinner : min (q 0 - q 2) (q 0 - q 1) = q 0 - q 1 :=
    min_eq_right (by linarith)
  rw [ha, hb, hc, hinner]
  exact min_comm _ _

/-- No two lower reported components can separate faster than twice coordinate uncertainty. -/
lemma pair_gap_box {eta : ℝ} {q z : Vec} (hb : Box eta q z) (i j : Fin 3) :
    |q i - q j| - 2 * eta ≤ |z i - z j| := by
  have hi := abs_le.mp (hb i)
  have hj := abs_le.mp (hb j)
  have hz0 := le_abs_self (z i - z j)
  have hz1 := neg_le_abs (z i - z j)
  rcases le_total (q j) (q i) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith

/-- Paper Theorem 5a: lower bound for the cut margin on a coordinate box. -/
theorem cut_box_lower {eta : ℝ} {q z : Vec} (hb : Box eta q z) :
    max 0 (cutMargin q - 2 * eta) ≤ cutMargin z := by
  have h1 := pair_gap_box hb 1 2
  have h2 := pair_gap_box hb 2 0
  have h3 := pair_gap_box hb 0 1
  have hm1 : cutMargin q ≤ |q 1 - q 2| := min_le_left _ _
  have hm2 : cutMargin q ≤ |q 2 - q 0| :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hm3 : cutMargin q ≤ |q 0 - q 1| :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  unfold cutMargin at hm1 hm2 hm3 ⊢
  rw [max_le_iff]
  constructor
  · exact le_min (abs_nonneg _) (le_min (abs_nonneg _) (abs_nonneg _))
  · exact le_min (by linarith) (le_min (by linarith) (by linarith))

/-- Paper Theorem 5b, the ordered witness for the exact tree-margin minimum. -/
theorem tree_box_attainment {eta : ℝ} {q : Vec} (heta : 0 ≤ eta) (hq : Prob q)
    (h01 : q 1 ≤ q 0) (h12 : q 2 ≤ q 1) :
    ∃ z, Prob z ∧ Box eta q z ∧
      treeMargin z = max 0 (treeMargin q - 2 * eta) := by
  let d := min eta ((q 1 - q 2) / 2)
  let z : Vec := ![q 0, q 1 - d, q 2 + d]
  have hd0 : 0 ≤ d := le_min heta (by linarith)
  have hde : d ≤ eta := min_le_left _ _
  have hdg : d ≤ (q 1 - q 2) / 2 := min_le_right _ _
  have hz01 : z 1 ≤ z 0 := by dsimp [z]; linarith
  have hz12 : z 2 ≤ z 1 := by dsimp [z]; linarith
  have hz : Prob z := by
    constructor
    · intro i
      have hn0 := hq.1 0
      have hn1 := hq.1 1
      have hn2 := hq.1 2
      fin_cases i <;> simp [z] <;> linarith
    · have hs := hq.2
      simp [total, z] at hs ⊢
      linarith
  refine ⟨z, hz, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [z, abs_of_nonneg hd0, abs_of_nonpos (by linarith : -d ≤ 0)] <;>
      linarith
  · rw [tree_margin_sorted hz hz01 hz12, tree_margin_sorted hq h01 h12]
    dsimp [z, d]
    rcases le_total eta ((q 1 - q 2) / 2) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [min_eq_right h, max_eq_left (by linarith)]
      ring

/-- Paper Proposition 6a: zero reported mass cannot retain positive true mass. -/
theorem positive_survives {e : ℝ} {p q : Vec}
    (he : 0 ≤ e) (he1 : e < 1) (hp : Prob p) (hq : Prob q)
    (hr : Reachable e p q) (j : Fin 3) (hpj : 0 < p j) : 0 < q j := by
  have hd := (reachable_iff he (le_of_lt he1) hp hq).mp hr j
  have hpos : 0 < (1 - e) * p j := mul_pos (by linarith) hpj
  exact lt_of_lt_of_le hpos hd

/-- Paper Proposition 6b: the sorted sharp threshold is attained by a finite positive tree. -/
theorem positive_tree_attainer {q : Vec} (hq : Prob q)
    (_h01 : q 1 ≤ q 0) (h12 : q 2 ≤ q 1)
    (hmin : 0 < q 2) (hspread : q 2 < q 0) :
    let e := q 1 - q 2
    let t := q 2 / (1 - e)
    0 < t ∧ t < 1 / 3 ∧ Reachable e (spoke t) q := by
  have hs := hq.2
  unfold total at hs
  have hn0 := hq.1 0
  have hn1 := hq.1 1
  have hk : 0 < 1 - (q 1 - q 2) := by linarith
  have he0 : 0 ≤ q 1 - q 2 := by linarith
  have he1 : q 1 - q 2 ≤ 1 := by linarith
  dsimp
  have ht0 : 0 < q 2 / (1 - (q 1 - q 2)) := div_pos hmin hk
  have ht1 : q 2 / (1 - (q 1 - q 2)) < 1 / 3 := by
    apply (div_lt_iff₀ hk).mpr
    linarith
  refine ⟨ht0, ht1, ?_⟩
  apply (reachable_iff he0 he1 (spoke_prob (le_of_lt ht0) (by linarith)) hq).mpr
  intro j
  have hcancel : (1 - (q 1 - q 2)) * (q 2 / (1 - (q 1 - q 2))) = q 2 := by
    field_simp [ne_of_gt hk]
  fin_cases j <;> simp [spoke] <;> nlinarith

end QuartetErrors

namespace QuartetErrors

/-- Paper Theorem 5b: matching lower bound for arbitrary normalized points in the box. -/
theorem tree_box_lower {eta : ℝ} {q z : Vec} (hq : Prob q) (hz : Prob z)
    (h01 : q 1 ≤ q 0) (h12 : q 2 ≤ q 1) (hb : Box eta q z) :
    max 0 (treeMargin q - 2 * eta) ≤ treeMargin z := by
  rw [tree_margin_sorted hq h01 h12]
  have h0 := abs_le.mp (hb 0)
  have h1 := abs_le.mp (hb 1)
  have h2 := abs_le.mp (hb 2)
  have hs := hz.2
  unfold total at hs
  have hn : 0 ≤ treeMargin z := by
    unfold treeMargin
    exact le_min (le_trans (abs_nonneg _) (le_max_left _ _))
      (le_min (le_trans (abs_nonneg _) (le_max_left _ _))
        (le_trans (abs_nonneg _) (le_max_left _ _)))
  by_cases hgap : 0 ≤ q 1 - q 2 - 2 * eta
  · rw [max_eq_right hgap]
    have hz02 : z 2 ≤ z 0 := by linarith
    have hz12 : z 2 ≤ z 1 := by linarith
    unfold treeMargin
    apply le_min
    · exact le_trans (by linarith [le_abs_self (z 1 - z 2)]) (le_max_left _ _)
    apply le_min
    · exact le_trans (by linarith [neg_le_abs (z 2 - z 0)]) (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)
  · rw [max_eq_left (le_of_not_ge hgap)]
    exact hn

/-- Paper Theorem 5c: the cut lower bound is also attained in every coordinate box. -/
theorem cut_box_attainment {eta : ℝ} {q : Vec} (heta : 0 ≤ eta) (hq : Prob q)
    (h01 : q 1 ≤ q 0) (h12 : q 2 ≤ q 1) :
    ∃ z, Prob z ∧ Box eta q z ∧
      cutMargin z = max 0 (cutMargin q - 2 * eta) := by
  by_cases hg : q 1 - q 2 ≤ q 0 - q 1
  · let d := min eta ((q 1 - q 2) / 2)
    let z : Vec := ![q 0, q 1 - d, q 2 + d]
    have hd0 : 0 ≤ d := le_min heta (by linarith)
    have hde : d ≤ eta := min_le_left _ _
    have hdg : d ≤ (q 1 - q 2) / 2 := min_le_right _ _
    have hz01 : z 1 ≤ z 0 := by dsimp [z]; linarith
    have hz12 : z 2 ≤ z 1 := by dsimp [z]; linarith
    have hz : Prob z := by
      constructor
      · intro i
        have hn0 := hq.1 0
        have hn1 := hq.1 1
        have hn2 := hq.1 2
        fin_cases i <;> simp [z] <;> linarith
      · have hs := hq.2
        simp [total, z] at hs ⊢
        linarith
    have hb : Box eta q z := by
      intro i
      fin_cases i <;> simp [z, abs_of_nonneg hd0,
        abs_of_nonpos (by linarith : -d ≤ 0)] <;> linarith
    refine ⟨z, hz, hb, ?_⟩
    rw [cut_margin_sorted hz01 hz12, cut_margin_sorted h01 h12,
      min_eq_right hg]
    dsimp [z]
    rw [min_eq_right (by linarith)]
    dsimp [d]
    rcases le_total eta ((q 1 - q 2) / 2) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  · have hgl : q 0 - q 1 ≤ q 1 - q 2 := by linarith
    let d := min eta ((q 0 - q 1) / 2)
    let z : Vec := ![q 0 - d, q 1 + d, q 2]
    have hd0 : 0 ≤ d := le_min heta (by linarith)
    have hde : d ≤ eta := min_le_left _ _
    have hdg : d ≤ (q 0 - q 1) / 2 := min_le_right _ _
    have hz01 : z 1 ≤ z 0 := by dsimp [z]; linarith
    have hz12 : z 2 ≤ z 1 := by dsimp [z]; linarith
    have hz : Prob z := by
      constructor
      · intro i
        have hn0 := hq.1 0
        have hn1 := hq.1 1
        have hn2 := hq.1 2
        fin_cases i <;> simp [z] <;> linarith
      · have hs := hq.2
        simp [total, z] at hs ⊢
        linarith
    have hb : Box eta q z := by
      intro i
      fin_cases i <;> simp [z, abs_of_nonneg hd0,
        abs_of_nonpos (by linarith : -d ≤ 0)] <;> linarith
    refine ⟨z, hz, hb, ?_⟩
    rw [cut_margin_sorted hz01 hz12, cut_margin_sorted h01 h12,
      min_eq_left hgl]
    dsimp [z]
    rw [min_eq_left (by linarith)]
    dsimp [d]
    rcases le_total eta ((q 0 - q 1) / 2) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring

end QuartetErrors
