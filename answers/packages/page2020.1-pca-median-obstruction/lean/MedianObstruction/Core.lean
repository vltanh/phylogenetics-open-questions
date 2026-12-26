import MedianObstruction.Defs

namespace MedianObstruction

lemma max_shift (a b c : ℝ) : max (a + c) (b + c) = max a b + c := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
  · rw [max_eq_left h, max_eq_left (by linarith)]

lemma dist_nonneg (p q : Point) : 0 ≤ dist p q :=
  le_trans (abs_nonneg _) (le_max_left _ _)

lemma dist_x (p q : Point) : |p.1 - q.1| ≤ dist p q := le_max_left _ _
lemma dist_y (p q : Point) : |p.2 - q.2| ≤ dist p q :=
  le_trans (le_max_left _ _) (le_max_right _ _)
lemma dist_xy (p q : Point) : |(p.1 - p.2) - (q.1 - q.2)| ≤ dist p q :=
  le_trans (le_max_right _ _) (le_max_right _ _)

lemma dist_zero_iff (p q : Point) : dist p q = 0 ↔ p = q := by
  constructor
  · intro h
    have hx := dist_x p q
    have hy := dist_y p q
    rw [h] at hx hy
    have ex : p.1 - q.1 = 0 := abs_eq_zero.mp (le_antisymm hx (abs_nonneg _))
    have ey : p.2 - q.2 = 0 := abs_eq_zero.mp (le_antisymm hy (abs_nonneg _))
    exact Prod.ext (by linarith) (by linarith)
  · rintro rfl
    simp [dist]

lemma dist_symm (p q : Point) : dist p q = dist q p := by
  simp only [dist, abs_sub_comm]

lemma dist_triangle (p q z : Point) : dist p z ≤ dist p q + dist q z := by
  have hx : |p.1 - z.1| ≤ dist p q + dist q z := by
    calc
      |p.1 - z.1| = |(p.1 - q.1) + (q.1 - z.1)| := by congr 1; ring
      _ ≤ |p.1 - q.1| + |q.1 - z.1| := abs_add_le _ _
      _ ≤ _ := add_le_add (dist_x p q) (dist_x q z)
  have hy : |p.2 - z.2| ≤ dist p q + dist q z := by
    calc
      |p.2 - z.2| = |(p.2 - q.2) + (q.2 - z.2)| := by congr 1; ring
      _ ≤ |p.2 - q.2| + |q.2 - z.2| := abs_add_le _ _
      _ ≤ _ := add_le_add (dist_y p q) (dist_y q z)
  have hxy : |(p.1 - p.2) - (z.1 - z.2)| ≤ dist p q + dist q z := by
    calc
      |(p.1 - p.2) - (z.1 - z.2)| =
          |((p.1 - p.2) - (q.1 - q.2)) + ((q.1 - q.2) - (z.1 - z.2))| := by
        congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add (dist_xy p q) (dist_xy q z)
  exact max_le hx (max_le hy hxy)

lemma anchors_distance {c : ℝ} (hc : 0 ≤ c) : dist (down c) (left c) = 2 * c := by
  have habs : |c - -c| = 2 * c := by
    rw [show c - -c = 2 * c by ring, abs_of_nonneg (by positivity)]
  have hle : c ≤ 2 * c := by linarith
  simp only [dist, down, left, zero_sub, neg_neg, sub_zero, abs_neg,
    abs_of_nonneg hc, habs, max_eq_right hle]

lemma center_anchor_distance {h c : ℝ} (hh : 0 ≤ h) (hc : h ≤ c) :
    dist (center h) (down c) = c ∧ dist (center h) (left c) = c := by
  have hcn : 0 ≤ c := le_trans hh hc
  have hch : 0 ≤ c - h := sub_nonneg.mpr hc
  constructor <;>
    simp only [dist, center, down, left] <;>
    simp only [sub_zero, zero_sub, sub_self, neg_sub_neg] <;>
    simp [abs_of_nonneg hh, abs_of_nonneg hcn, abs_of_nonneg hch,
      abs_of_nonpos (by linarith : -h ≤ 0),
      abs_of_nonpos (by linarith : h - c ≤ 0),
      abs_of_nonpos (by linarith : -c ≤ 0),
      max_eq_right hc, max_eq_right (by linarith : c - h ≤ c),
      max_eq_left hc, max_eq_left (by linarith : c - h ≤ c)] <;> ring

theorem median_lower {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r) (hs : h ≤ s)
    (x : Point) : 2 * r + 2 * s + dist (center h) x ≤ medianLoss h r s x := by
  have hR := dist_triangle (down r) x (left r)
  have hS := dist_triangle (down s) x (left s)
  rw [anchors_distance (le_trans hh hr), dist_symm x (left r)] at hR
  rw [anchors_distance (le_trans hh hs), dist_symm x (left s)] at hS
  norm_num [medianLoss, total, sample] at *
  linarith

theorem median_at_center {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r) (hs : h ≤ s) :
    medianLoss h r s (center h) = 2 * r + 2 * s := by
  obtain ⟨hR, hL⟩ := center_anchor_distance hh hr
  obtain ⟨hS, hT⟩ := center_anchor_distance hh hs
  have hzero : dist (center h) (center h) = 0 := (dist_zero_iff _ _).2 rfl
  simp [medianLoss, total, sample, dist_symm (down r) (center h), dist_symm (down s) (center h),
    dist_symm (left r) (center h), dist_symm (left s) (center h), hR, hL, hS, hT, hzero]
  <;> ring

theorem unique_median {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r) (hs : h ≤ s)
    (x : Point) : medianLoss h r s x ≤ 2 * r + 2 * s ↔ x = center h := by
  constructor
  · intro hx
    have hl := median_lower hh hr hs x
    have hz : dist (center h) x = 0 := le_antisymm (by linarith) (dist_nonneg _ _)
    exact ((dist_zero_iff _ _).mp hz).symm
  · rintro rfl
    exact le_of_eq (median_at_center hh hr hs)

lemma gap_nonneg (u v : ℝ) : 0 ≤ gap u v := by
  by_cases hu : u ≤ 0
  · by_cases hv : v ≤ 0
    · exact le_trans (le_min (by linarith) (by linarith)) (le_max_left _ _)
    · have h : 0 ≤ min v (v - u) := le_min (by linarith) (by linarith)
      exact le_trans h (le_trans (le_max_right _ _) (le_max_right _ _))
  · by_cases hv : v ≤ u
    · have h : 0 ≤ min u (u - v) := le_min (by linarith) (by linarith)
      exact le_trans h (le_trans (le_max_left _ _) (le_max_right _ _))
    · have h : 0 ≤ min v (v - u) := le_min (by linarith) (by linarith)
      exact le_trans h (le_trans (le_max_right _ _) (le_max_right _ _))

lemma gap_swap (u v : ℝ) : gap u v = gap v u := by
  simp only [gap, min_comm, max_comm]

lemma gap_zero_top {u v : ℝ} (hu : u ≤ 0) (hv : v ≤ 0) :
    gap u v = min (-u) (-v) := by
  unfold gap
  apply max_eq_left
  apply max_le
  · exact le_trans (min_le_left _ _) (le_trans hu (le_min (by linarith) (by linarith)))
  · exact le_trans (min_le_left _ _) (le_trans hv (le_min (by linarith) (by linarith)))

lemma gap_x_top {u v : ℝ} (hu : 0 ≤ u) (hvu : v ≤ u) :
    gap u v = min u (u - v) := by
  have hn : 0 ≤ min u (u - v) := le_min hu (by linarith)
  unfold gap
  rw [max_eq_left (show min v (v - u) ≤ min u (u - v) from
    le_trans (min_le_right _ _) (le_trans (by linarith) hn))]
  exact max_eq_right (le_trans (min_le_left _ _) (le_trans (by linarith) hn))

lemma gap_y_top {u v : ℝ} (hv : 0 ≤ v) (huv : u ≤ v) :
    gap u v = min v (v - u) := by
  rw [gap_swap]
  exact gap_x_top hv huv

lemma residual_nonneg (a b : ℝ) (p : Point) : 0 ≤ residual a b p := gap_nonneg _ _

/-- Every point on the line gives a distance upper bound for the line residual. -/
lemma residual_le_dist {a b : ℝ} {p q : Point} (hq : OnLine a b q) :
    residual a b p ≤ dist p q := by
  have hx := (abs_le.mp (dist_x p q))
  have hy := (abs_le.mp (dist_y p q))
  have hxy := (abs_le.mp (dist_xy p q))
  unfold residual gap
  rcases hq with ⟨hqx, hqy⟩ | ⟨hqy, hqx⟩ | ⟨hqq, hqa⟩
  · apply max_le
    · exact le_trans (min_le_left _ _) (by linarith)
    · apply max_le
      · exact le_trans (min_le_left _ _) (by linarith)
      · exact le_trans (min_le_left _ _) (by linarith)
  · apply max_le
    · exact le_trans (min_le_right _ _) (by linarith)
    · apply max_le
      · exact le_trans (min_le_left _ _) (by linarith)
      · exact le_trans (min_le_left _ _) (by linarith)
  · apply max_le
    · exact le_trans (min_le_left _ _) (by linarith)
    · apply max_le
      · exact le_trans (min_le_right _ _) (by linarith)
      · exact le_trans (min_le_right _ _) (by linarith)

end MedianObstruction
