import BoundedRate.Rooted

namespace BoundedRate

theorem root_bound_four (R L a A b B x : ℝ) (hR : 0 ≤ R) :
    RootBound R L a A b B x ↔
      A + x ≤ R * (a + x) ∧ A + x ≤ R * (b + L - x) ∧
      B + L - x ≤ R * (a + x) ∧ B + L - x ≤ R * (b + L - x) := by
  constructor
  · intro h
    have hA := le_trans (le_max_left (A + x) (B + L - x)) h
    have hB := le_trans (le_max_right (A + x) (B + L - x)) h
    have ha := mul_le_mul_of_nonneg_left (min_le_left (a + x) (b + L - x)) hR
    have hb := mul_le_mul_of_nonneg_left (min_le_right (a + x) (b + L - x)) hR
    exact ⟨le_trans hA ha, le_trans hA hb, le_trans hB ha, le_trans hB hb⟩
  · rintro ⟨hAa, hAb, hBa, hBb⟩
    unfold RootBound rootFar rootNear
    by_cases h : a + x ≤ b + L - x
    · rw [min_eq_left h]
      exact max_le hAa hBa
    · rw [min_eq_right (le_of_not_ge h)]
      exact max_le hAb hBb

theorem move_right (R L a A b B x y : ℝ) (hR : 1 ≤ R)
    (hxy : x ≤ y) (hbal : 2 * y ≤ L + b - a)
    (hx : RootBound R L a A b B x) : RootBound R L a A b B y := by
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨hAa, hAb, hBa, hBb⟩ := (root_bound_four R L a A b B x hR0).mp hx
  have hp := mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr hxy)
  have hq := mul_nonneg hR0 (sub_nonneg.mpr hxy)
  have hAy : A + y ≤ R * (a + y) := by nlinarith
  have hBy : B + L - y ≤ R * (a + y) := by nlinarith
  unfold RootBound rootFar rootNear
  rw [min_eq_left (by linarith : a + y ≤ b + L - y)]
  exact max_le hAy hBy

theorem move_left (R L a A b B x y : ℝ) (hR : 1 ≤ R)
    (hyx : y ≤ x) (hbal : L + b - a ≤ 2 * y)
    (hx : RootBound R L a A b B x) : RootBound R L a A b B y := by
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨hAa, hAb, hBa, hBb⟩ := (root_bound_four R L a A b B x hR0).mp hx
  have hp := mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr hyx)
  have hq := mul_nonneg hR0 (sub_nonneg.mpr hyx)
  have hAy : A + y ≤ R * (b + L - y) := by nlinarith
  have hBy : B + L - y ≤ R * (b + L - y) := by nlinarith
  unfold RootBound rootFar rootNear
  rw [min_eq_right (by linarith : b + L - y ≤ a + y)]
  exact max_le hAy hBy

theorem balanced_range (L a b : ℝ) (hL : 0 ≤ L) :
    0 ≤ balanced L a b ∧ balanced L a b ≤ L := by
  exact ⟨le_max_left _ _, max_le hL (min_le_left _ _)⟩

/-- Theorem 3: balancing the nearest leaves preserves every feasible rate bound. -/
theorem balance_optimal (R L a A b B x : ℝ) (hR : 1 ≤ R)
    (hx0 : 0 ≤ x) (hxL : x ≤ L) (hx : RootBound R L a A b B x) :
    RootBound R L a A b B (balanced L a b) := by
  have hL : 0 ≤ L := le_trans hx0 hxL
  by_cases hlo : (L + b - a) / 2 ≤ 0
  · have heq : balanced L a b = 0 := by
      unfold balanced
      exact max_eq_left (le_trans (min_le_right _ _) hlo)
    rw [heq]
    exact move_left R L a A b B x 0 hR hx0 (by linarith) hx
  · by_cases hhi : L ≤ (L + b - a) / 2
    · have heq : balanced L a b = L := by
        simp [balanced, min_eq_left hhi, max_eq_right hL]
      rw [heq]
      exact move_right R L a A b B x L hR hxL (by linarith) hx
    · have hc0 : 0 ≤ (L + b - a) / 2 := le_of_lt (lt_of_not_ge hlo)
      have hcL : (L + b - a) / 2 ≤ L := le_of_lt (lt_of_not_ge hhi)
      have heq : balanced L a b = (L + b - a) / 2 := by
        simp [balanced, min_eq_right hcL, max_eq_right hc0]
      rw [heq]
      by_cases hx : x ≤ (L + b - a) / 2
      · exact move_right R L a A b B x ((L + b - a) / 2) hR hx (by linarith) ‹RootBound R L a A b B x›
      · exact move_left R L a A b B x ((L + b - a) / 2) hR
          (le_of_not_ge hx) (by linarith) ‹RootBound R L a A b B x›

theorem balanced_positive (L a b : ℝ) (hL : 0 < L) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < rootNear L a b (balanced L a b) := by
  by_cases hlo : (L + b - a) / 2 ≤ 0
  · have heq : balanced L a b = 0 :=
      max_eq_left (le_trans (min_le_right _ _) hlo)
    rw [heq]
    unfold rootNear
    apply lt_min <;> linarith
  · by_cases hhi : L ≤ (L + b - a) / 2
    · have heq : balanced L a b = L := by
        simp [balanced, min_eq_left hhi, max_eq_right (le_of_lt hL)]
      rw [heq]
      unfold rootNear
      apply lt_min <;> linarith
    · have hc0 : 0 < (L + b - a) / 2 := lt_of_not_ge hlo
      have hcL : (L + b - a) / 2 < L := lt_of_not_ge hhi
      have heq : balanced L a b = (L + b - a) / 2 := by
        simp [balanced, min_eq_right (le_of_lt hcL), max_eq_right (le_of_lt hc0)]
      rw [heq]
      unfold rootNear
      apply lt_min <;> linarith

theorem edge_root_iff (R L x : ℝ) (hR : 1 ≤ R) (hx0 : 0 ≤ x) (hxL : x ≤ L)
    (a b : Tree) (ha : Nonnegative a) (hb : Nonnegative b) :
    (∃ h, Dates R (edgeTree L x a b) h) ↔
      Clock R a ∧ Clock R b ∧
      RootBound R L (minDepth a) (maxDepth a) (minDepth b) (maxDepth b) x := by
  have ht : Nonnegative (edgeTree L x a b) := ⟨⟨hx0, ha⟩, ⟨by linarith, hb⟩⟩
  rw [feasible_iff_clock R hR _ ht]
  change (max (x + maxDepth a) (L - x + maxDepth b) ≤
    R * min (x + minDepth a) (L - x + minDepth b)) ∧
    Clock R (.stem x a) ∧ Clock R (.stem (L - x) b) ↔ _
  rw [clock_stem_iff R x hR hx0 a,
    clock_stem_iff R (L - x) hR (by linarith) b]
  unfold RootBound rootFar rootNear
  have haM : x + maxDepth a = maxDepth a + x := by ring
  have hbM : L - x + maxDepth b = maxDepth b + L - x := by ring
  have ham : x + minDepth a = minDepth a + x := by ring
  have hbm : L - x + minDepth b = minDepth b + L - x := by ring
  rw [haM, hbM, ham, hbm]
  tauto

/-- Theorem 4: exact edge feasibility in terms of the minimum attainable rate range. -/
theorem edge_optimum_iff (R L : ℝ) (hR : 1 ≤ R) (hL : 0 < L)
    (a b : Tree) (ha : Regular a) (hb : Regular b) :
    (∃ x, 0 ≤ x ∧ x ≤ L ∧ ∃ h, Dates R (edgeTree L x a b) h) ↔
      edgeNeed L (summary a) (summary b) ≤ R := by
  have sa := summary_depths a
  have sb := summary_depths b
  have na := regular_nonnegative a ha
  have nb := regular_nonnegative b hb
  have hp := balanced_positive L (minDepth a) (minDepth b) hL
    (depth_bounds a na).1 (depth_bounds b nb).1
  simp only [edgeNeed, sa.1, sa.2, sb.1, sb.2, max_le_iff,
    div_le_iff₀ hp]
  constructor
  · rintro ⟨x, hx0, hxL, hx⟩
    obtain ⟨hca, hcb, hroot⟩ := (edge_root_iff R L x hR hx0 hxL a b na nb).mp hx
    refine ⟨⟨(summary_clock_iff R hR a ha).mp hca,
      (summary_clock_iff R hR b hb).mp hcb⟩, ?_⟩
    exact balance_optimal R L (minDepth a) (maxDepth a)
      (minDepth b) (maxDepth b) x hR hx0 hxL hroot
  · rintro ⟨⟨hca, hcb⟩, hroot⟩
    obtain ⟨hx0, hxL⟩ := balanced_range L (minDepth a) (minDepth b) (le_of_lt hL)
    refine ⟨balanced L (minDepth a) (minDepth b), hx0, hxL, ?_⟩
    exact (edge_root_iff R L _ hR hx0 hxL a b na nb).mpr
      ⟨(summary_clock_iff R hR a ha).mpr hca,
        (summary_clock_iff R hR b hb).mpr hcb, hroot⟩

theorem edge_need_one (L : ℝ) (a b : Tree) :
    1 ≤ edgeNeed L (summary a) (summary b) := by
  exact le_trans (summary_need_one a)
    (le_trans (le_max_left _ _) (le_max_left _ _))

theorem edge_attains (L : ℝ) (hL : 0 < L) (a b : Tree)
    (ha : Regular a) (hb : Regular b) :
    ∃ x, 0 ≤ x ∧ x ≤ L ∧
      ∃ h, Dates (edgeNeed L (summary a) (summary b)) (edgeTree L x a b) h := by
  exact (edge_optimum_iff _ L (edge_need_one L a b) hL a b ha hb).mpr le_rfl

/-- Theorem 5: every feasible position, with no numerical optimization. -/
theorem root_interval (R L a A b B x : ℝ) (hR : 1 < R) :
    (0 ≤ x ∧ x ≤ L ∧ RootBound R L a A b B x) ↔
      lowerRoot R L a A b B ≤ x ∧ x ≤ upperRoot R L a A b B := by
  have hrm : 0 < R - 1 := by linarith
  have hrp : 0 < R + 1 := by linarith
  rw [root_bound_four R L a A b B x (by linarith)]
  unfold lowerRoot upperRoot
  simp only [max_le_iff, le_min_iff, div_le_iff₀ hrm, div_le_iff₀ hrp,
    le_div_iff₀ hrp]
  have hu : x ≤ L - (B - R * b) / (R - 1) ↔
      B + L - x ≤ R * (b + L - x) := by
    have heq : x ≤ L - (B - R * b) / (R - 1) ↔
        (B - R * b) / (R - 1) ≤ L - x := by constructor <;> intro h <;> linarith
    rw [heq, div_le_iff₀ hrm]
    constructor <;> intro h <;> nlinarith
  rw [hu]
  constructor
  · rintro ⟨h0, hL, h1, h2, h3, h4⟩
    refine ⟨⟨h0, ?_, ?_⟩, hL, h4, ?_⟩ <;> nlinarith
  · rintro ⟨⟨h0, h1, h3⟩, hL, h4, h2⟩
    refine ⟨h0, hL, ?_, ?_, ?_, h4⟩ <;> nlinarith

theorem exact_clock_position (L a A b B x : ℝ) (ha : a ≤ A) (hb : b ≤ B) :
    RootBound 1 L a A b B x ↔ A = a ∧ B = b ∧ x = (L + b - a) / 2 := by
  rw [root_bound_four 1 L a A b B x (by norm_num)]
  simp only [one_mul]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    constructor
    · exact le_rfl
    constructor
    · linarith
    constructor <;> linarith

end BoundedRate
