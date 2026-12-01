import MedianObstruction.Lines

namespace MedianObstruction

theorem bestFit_on_segment {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r) (hrs : r ≤ s)
    (i : Fin 5) : OnSegment (down s) (left s) (bestFit r s i) := by
  refine ⟨(![0, r, s, -r, -s] : Fin 5 → ℝ) i, ?_⟩
  fin_cases i <;> apply Prod.ext <;> dsimp [bestFit, mix, down, left] <;>
    simp only [max_def] <;> split_ifs <;> linarith

theorem centeredFit_on_segment {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r) (hrs : r ≤ s)
    (i : Fin 5) : OnSegment (down s) (-s, -h) (centeredFit h r s i) := by
  refine ⟨(![-h, r - h, s - h, -r, -s] : Fin 5 → ℝ) i, ?_⟩
  fin_cases i <;> apply Prod.ext <;> dsimp [centeredFit, mix, center, down] <;>
    simp only [max_def] <;> split_ifs <;> linarith

lemma bestFit_distances {h r s : ℝ} (hh : 0 ≤ h) (i : Fin 5) :
    dist (sample h r s i) (bestFit r s i) = (![h, 0, 0, 0, 0] : Fin 5 → ℝ) i := by
  fin_cases i <;> dsimp [sample, bestFit, center, down, left, dist] <;>
    ring_nf <;> simp [abs_of_nonneg hh, abs_neg, max_eq_left hh, max_eq_right hh]

lemma centeredFit_distances {h r s : ℝ} (hh : 0 ≤ h) (i : Fin 5) :
    dist (sample h r s i) (centeredFit h r s i) =
      (![0, 0, 0, h, h] : Fin 5 → ℝ) i := by
  fin_cases i <;> dsimp [sample, centeredFit, center, down, left, dist] <;>
    ring_nf <;> simp [abs_of_nonneg hh, abs_neg, max_eq_left hh, max_eq_right hh]

theorem bestFit_loss {h r s : ℝ} (hh : 0 ≤ h) : fitLoss h r s (bestFit r s) = h := by
  simp only [fitLoss, total, bestFit_distances hh]
  norm_num

theorem centeredFit_loss {h r s : ℝ} (hh : 0 ≤ h) :
    fitLoss h r s (centeredFit h r s) = 2 * h := by
  simp only [fitLoss, total, centeredFit_distances hh]
  norm_num
  <;> ring

lemma project_embed (H k : ℝ) (p : Point) : project k (embed H k p) = p := by
  apply Prod.ext <;> simp [project, embed] <;> ring

lemma metricUpper_nonneg {u v : Dissimilarity} {d : ℝ} (hd : MetricUpper u v d) : 0 ≤ d := by
  have h := hd 0 0
  simpa using h

/-- Discarding coordinates is 1-Lipschitz for the tropical metric. -/
theorem project_distance_le {u v : Dissimilarity} {d : ℝ}
    (hd : MetricUpper u v d) (k : ℝ) : dist (project k u) (project k v) ≤ d := by
  have h01 := hd 0 1
  have h10 := hd 1 0
  have h51 := hd 5 1
  have h15 := hd 1 5
  have h05 := hd 0 5
  have h50 := hd 5 0
  apply max_le
  · apply abs_le.mpr
    dsimp [project]
    constructor <;> linarith
  · apply max_le
    · apply abs_le.mpr
      dsimp [project]
      constructor <;> linarith
    · apply abs_le.mpr
      dsimp [project]
      constructor <;> linarith

lemma embed_metricUpper (H k : ℝ) (p q : Point) (d : ℝ) :
    MetricUpper (embed H k p) (embed H k q) d ↔ dist p q ≤ d := by
  constructor
  · intro hd
    simpa only [project_embed] using project_distance_le hd k
  · intro hd
    have hn := le_trans (dist_nonneg p q) hd
    obtain ⟨hx0, hx1⟩ := abs_le.mp (le_trans (dist_x p q) hd)
    obtain ⟨hy0, hy1⟩ := abs_le.mp (le_trans (dist_y p q) hd)
    obtain ⟨hxy0, hxy1⟩ := abs_le.mp (le_trans (dist_xy p q) hd)
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [embed] <;> linarith

private lemma normalized_max (c x y t : ℝ) :
    c + (max (x + t) y - max t 0) = max ((c + x) + t) (c + y) - max t 0 := by
  rw [show (c + x) + t = (x + t) + c by ring,
    show c + y = y + c by ring, max_shift]
  ring

lemma embed_mix (H k : ℝ) (p q : Point) (t : ℝ) (i : Fin 6) :
    embed H k (mix p q t) i = max (embed H k p i + t) (embed H k q i) + - max t 0 := by
  fin_cases i
  · simpa [embed, mix, sub_eq_add_neg, add_assoc] using normalized_max (H - k) p.1 q.1 t
  · simpa [embed, mix, sub_eq_add_neg, add_assoc] using normalized_max H 0 0 t
  · simpa [embed, mix, sub_eq_add_neg, add_assoc] using normalized_max H 0 0 t
  · simpa [embed, mix, sub_eq_add_neg, add_assoc] using normalized_max H 0 0 t
  · simpa [embed, mix, sub_eq_add_neg, add_assoc] using normalized_max H 0 0 t
  · simpa [embed, mix, sub_eq_add_neg, add_assoc] using normalized_max (H - k) p.2 q.2 t

theorem embed_segment {p q z : Point} (hz : OnSegment p q z) (H k : ℝ) :
    OnFullSegment (embed H k p) (embed H k q) (embed H k z) := by
  obtain ⟨t, rfl⟩ := hz
  exact ⟨t, - max t 0, embed_mix H k p q t⟩

/-- Coordinate restriction commutes with projective tropical combinations. -/
theorem project_segment {u v x : Dissimilarity} (hx : OnFullSegment u v x) (k : ℝ) :
    OnSegment (project k u) (project k v) (project k x) := by
  obtain ⟨t, c, hx⟩ := hx
  let l := t + u 1 - v 1
  have hm (i : Fin 6) :
      max (u i + t) (v i) =
        max ((u i - u 1 + k) + l) (v i - v 1 + k) + (v 1 - k) := by
    rw [← max_shift]
    congr 1 <;> (try dsimp [l]) <;> ring
  have hbase : max (u 1 + t) (v 1) = max l 0 + v 1 := by
    rw [← max_shift]
    congr 1 <;> (try dsimp [l]) <;> ring
  refine ⟨l, ?_⟩
  apply Prod.ext
  · change x 0 - x 1 + k =
      max ((u 0 - u 1 + k) + l) (v 0 - v 1 + k) - max l 0
    rw [hx 0, hx 1, hm 0, hbase]
    ring
  · change x 5 - x 1 + k =
      max ((u 5 - u 1 + k) + l) (v 5 - v 1 + k) - max l 0
    rw [hx 5, hx 1, hm 5, hbase]
    ring

theorem all_same_binary_topology {H k h r s : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hr : h ≤ r) (hrs : r ≤ s) (hH : k + s < H) (i : Fin 5) :
    BalancedFourTree (fullSample H k h r s i) := by
  fin_cases i <;> norm_num [BalancedFourTree, fullSample, sample, embed, center, down, left]
  all_goals exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end MedianObstruction
