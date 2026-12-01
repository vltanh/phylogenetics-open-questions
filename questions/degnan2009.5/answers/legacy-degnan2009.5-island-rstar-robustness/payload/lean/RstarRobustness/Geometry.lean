import RstarRobustness.Defs

namespace RstarRobustness

theorem admissible_coord_le_one {w : Triple → ℝ} (hw : Admissible w) (i : Triple) :
    w i ≤ 1 := by
  have h0 := hw.1 0
  have h1 := hw.1 1
  have h2 := hw.1 2
  have hs := hw.2
  unfold sum3 at hs
  fin_cases i <;> norm_num at * <;> linarith

theorem unit_simplex (i : Triple) : Simplex (unit i) := by
  constructor
  · intro j
    unfold unit
    split_ifs <;> norm_num
  · fin_cases i <;> norm_num [sum3, unit]

theorem fill_simplex {w : Triple → ℝ} (hw : Admissible w) : Simplex (fill w) := by
  constructor
  · intro i
    unfold fill
    have := hw.1 i
    have := hw.2
    linarith
  · simp only [sum3, fill]
    ring

theorem triangle_sum (truth : Triple) (s b : ℝ) {v : Triple → ℝ}
    (hv : sum3 v = 1) : sum3 (triangle truth s b v) = 1 := by
  calc
    sum3 (triangle truth s b v) = 3 * base s b + (1 - s) + s * b * sum3 v := by
      fin_cases truth <;> simp [sum3, triangle] <;> ring
    _ = 1 := by rw [hv]; unfold base; ring

theorem triangle_simplex (truth : Triple) {s b : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {v : Triple → ℝ} (hv : Simplex v) : Simplex (triangle truth s b v) := by
  refine ⟨?_, triangle_sum truth s b hv.2⟩
  intro i
  have hbase : 0 ≤ base s b := by
    exact div_nonneg (mul_nonneg hs0 (sub_nonneg.mpr hb1)) (by norm_num)
  have hp := mul_nonneg (mul_nonneg hs0 hb0) (hv.1 i)
  have hi : 0 ≤ (if i = truth then 1 - s else 0 : ℝ) := by
    split_ifs <;> linarith
  unfold triangle
  linarith

theorem image_iff_triangle (truth : Triple) (s b : ℝ) (q : Triple → ℝ) :
    Image truth s b q ↔ ∃ v, Simplex v ∧ triangle truth s b v = q := by
  constructor
  · rintro ⟨w, hw, hq⟩
    refine ⟨fill w, fill_simplex hw, ?_⟩
    rw [← hq]
    funext i
    unfold triangle base fill observed ancestral
    ring
  · rintro ⟨v, hv, hq⟩
    refine ⟨v, ⟨hv.1, le_of_eq hv.2⟩, ?_⟩
    rw [← hq]
    funext i
    unfold observed ancestral triangle base
    rw [hv.2]
    ring

theorem image_coordinate_bounds {truth : Triple} {s b : ℝ} (hsb : 0 ≤ s * b)
    {q : Triple → ℝ} (hq : Image truth s b q) :
    sum3 q = 1 ∧ ∀ i, base s b + (if i = truth then 1 - s else 0) ≤ q i := by
  obtain ⟨v, hv, rfl⟩ := (image_iff_triangle truth s b q).mp hq
  refine ⟨triangle_sum truth s b hv.2, ?_⟩
  intro i
  unfold triangle
  have := mul_nonneg hsb (hv.1 i)
  linarith

theorem bounds_imply_image {truth : Triple} {s b : ℝ} (hsb : 0 < s * b)
    {q : Triple → ℝ} (hq : sum3 q = 1)
    (hl : ∀ i, base s b + (if i = truth then 1 - s else 0) ≤ q i) :
    Image truth s b q := by
  let v : Triple → ℝ := fun i =>
    (q i - (base s b + (if i = truth then 1 - s else 0))) / (s * b)
  have hnum :
      (q 0 - (base s b + (if (0 : Triple) = truth then 1 - s else 0))) +
      (q 1 - (base s b + (if (1 : Triple) = truth then 1 - s else 0))) +
      (q 2 - (base s b + (if (2 : Triple) = truth then 1 - s else 0))) = s * b := by
    unfold sum3 at hq
    fin_cases truth <;> norm_num [base] <;> linarith
  have hv : Simplex v := by
    constructor
    · intro i
      exact div_nonneg (sub_nonneg.mpr (hl i)) (le_of_lt hsb)
    · unfold sum3
      dsimp [v]
      rw [← add_div, ← add_div, hnum, div_self (ne_of_gt hsb)]
  apply (image_iff_triangle truth s b q).mpr
  refine ⟨v, hv, ?_⟩
  funext i
  dsimp [triangle, v]
  rw [mul_div_cancel₀ _ (ne_of_gt hsb)]
  ring

theorem image_iff_bounds {truth : Triple} {s b : ℝ} (hsb : 0 < s * b)
    (q : Triple → ℝ) :
    Image truth s b q ↔
      sum3 q = 1 ∧ ∀ i, base s b + (if i = truth then 1 - s else 0) ≤ q i := by
  exact ⟨image_coordinate_bounds (le_of_lt hsb),
    fun h => bounds_imply_image hsb h.1 h.2⟩

theorem margin_identity (truth j : Triple) (hj : j ≠ truth)
    (s b : ℝ) (w : Triple → ℝ) :
    observed truth s b w truth - observed truth s b w j =
      1 - s + s * b * (w truth - w j) := by
  simp [observed, ancestral, hj]
  ring

theorem sharp_margin_bound {truth j : Triple} (hj : j ≠ truth)
    {s b : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b)
    {w : Triple → ℝ} (hw : Admissible w) :
    1 - s * (1 + b) ≤ observed truth s b w truth - observed truth s b w j := by
  rw [margin_identity truth j hj]
  have hwj := admissible_coord_le_one hw j
  have hwt := hw.1 truth
  have hprod := mul_nonneg (mul_nonneg hs hb)
    (show 0 ≤ w truth - w j + 1 by linarith)
  nlinarith

theorem sharp_margin_attained {truth j : Triple} (hj : j ≠ truth) (s b : ℝ) :
    Admissible (unit j) ∧
    observed truth s b (unit j) truth - observed truth s b (unit j) j =
      1 - s * (1 + b) := by
  have hu := unit_simplex j
  refine ⟨⟨hu.1, le_of_eq hu.2⟩, ?_⟩
  rw [margin_identity truth j hj]
  simp [unit, hj, Ne.symm hj]
  ring

theorem uniform_robustness_iff (truth : Triple) {s b : ℝ}
    (hs : 0 ≤ s) (hb : 0 ≤ b) :
    UniformWins truth s b ↔ s * (1 + b) < 1 := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ : ∃ j : Triple, j ≠ truth := by
      fin_cases truth
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    obtain ⟨hu, he⟩ := sharp_margin_attained hj s b
    have hw := h (unit j) hu j hj
    linarith
  · intro h w hw j hj
    have hl := sharp_margin_bound hj hs hb hw
    linarith

theorem zero_signal_image (truth : Triple) : Image truth 1 0 (fun _ => 1 / 3) := by
  refine ⟨fun _ => 0, ⟨fun _ => le_rfl, by norm_num [sum3]⟩, ?_⟩
  funext i
  simp [observed, ancestral]

theorem pair_image_intersection {s b : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hb0 : 0 ≤ b) :
    (∃ q, Image 0 s b q ∧ Image 1 s b q) ↔ 1 ≤ s * (1 + b) := by
  have hsb0 : 0 ≤ s * b := mul_nonneg hs0 hb0
  constructor
  · rintro ⟨q, hq0, hq1⟩
    obtain ⟨hq, h0⟩ := image_coordinate_bounds hsb0 hq0
    obtain ⟨_, h1⟩ := image_coordinate_bounds hsb0 hq1
    have h00 := h0 0
    have h11 := h1 1
    have h02 := h0 2
    norm_num [base] at h00 h11 h02
    unfold sum3 at hq
    nlinarith
  · intro h
    by_cases hsb : 0 < s * b
    · let q : Triple → ℝ := ![base s b + (1 - s + s * b) / 2,
        base s b + (1 - s + s * b) / 2, base s b]
      have hq : sum3 q = 1 := by
        dsimp [sum3, q, base]
        ring
      refine ⟨q, bounds_imply_image hsb hq ?_, bounds_imply_image hsb hq ?_⟩
      all_goals
        intro i
        fin_cases i <;> norm_num [q] <;> nlinarith
    · have hsbz : s * b = 0 := by linarith
      have hs : s = 1 := by nlinarith
      have hb : b = 0 := by rw [hs] at hsbz; simpa using hsbz
      subst s
      subst b
      exact ⟨fun _ => 1 / 3, zero_signal_image 0, zero_signal_image 1⟩

theorem triple_image_intersection {s b : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hb0 : 0 ≤ b) :
    (∃ q, ∀ truth, Image truth s b q) ↔ 2 ≤ s * (2 + b) := by
  have hsb0 : 0 ≤ s * b := mul_nonneg hs0 hb0
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨hsum, h0⟩ := image_coordinate_bounds hsb0 (hq 0)
    obtain ⟨_, h1⟩ := image_coordinate_bounds hsb0 (hq 1)
    obtain ⟨_, h2⟩ := image_coordinate_bounds hsb0 (hq 2)
    have h00 := h0 0
    have h11 := h1 1
    have h22 := h2 2
    norm_num [base] at h00 h11 h22
    unfold sum3 at hsum
    nlinarith
  · intro h
    by_cases hsb : 0 < s * b
    · refine ⟨fun _ => 1 / 3, ?_⟩
      intro truth
      apply bounds_imply_image hsb (by norm_num [sum3])
      intro i
      by_cases hi : i = truth
      · simp [hi, base]
        nlinarith
      · simp [hi, base]
        nlinarith
    · have hsbz : s * b = 0 := by linarith
      have hs : s = 1 := by nlinarith
      have hb : b = 0 := by rw [hs] at hsbz; simpa using hsbz
      subst s
      subst b
      exact ⟨fun _ => 1 / 3, zero_signal_image⟩

/-- At one observational law compatible with two truths, every randomized
topology-only decision has error at least 1/2 for one of those truths. -/
theorem two_truth_error_bound {decision : Triple → ℝ} (hd : Simplex decision) :
    1 / 2 ≤ 1 - decision 0 ∨ 1 / 2 ≤ 1 - decision 1 := by
  have h2 := hd.1 2
  have hs := hd.2
  unfold sum3 at hs
  by_contra h
  push_neg at h
  linarith

/-- The corresponding lower bound when all three truths have the same law. -/
theorem three_truth_error_bound {decision : Triple → ℝ} (hd : Simplex decision) :
    ∃ i, 2 / 3 ≤ 1 - decision i := by
  have hs := hd.2
  unfold sum3 at hs
  by_contra h
  push_neg at h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  linarith

end RstarRobustness
