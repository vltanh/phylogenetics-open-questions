import MedianObstruction.Embedding

namespace MedianObstruction

/-- The full ambient median certificate; it does not assume the candidate is a tree. -/
theorem full_median_lower (H k h r s : ℝ) (x : Dissimilarity) (d : Fin 5 → ℝ)
    (hd : ∀ i, MetricUpper (fullSample H k h r s i) x (d i)) :
    2 * r + 2 * s + d 0 ≤ total d := by
  have hQ := hd 1 0 5
  have hS := hd 2 0 5
  have hR := hd 3 5 0
  have hT := hd 4 5 0
  norm_num [fullSample, sample, embed, down, left] at hQ hS hR hT
  unfold total
  linarith

theorem full_median_attained {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r) (hs : h ≤ s)
    (H k : ℝ) (i : Fin 5) :
    MetricUpper (fullSample H k h r s i) (embed H k (center h))
      ((![0, r, s, r, s] : Fin 5 → ℝ) i) := by
  unfold fullSample
  apply (embed_metricUpper _ _ _ _ _).mpr
  obtain ⟨hR, hL⟩ := center_anchor_distance hh hr
  obtain ⟨hS, hT⟩ := center_anchor_distance hh hs
  fin_cases i
  · simp [sample, dist]
  · simpa [sample, dist_symm (down r)] using le_of_eq hR
  · simpa [sample, dist_symm (down s)] using le_of_eq hS
  · simpa [sample, dist_symm (left r)] using le_of_eq hL
  · simpa [sample, dist_symm (left s)] using le_of_eq hT

theorem full_unique_median (H k h r s : ℝ) (x : Dissimilarity) (d : Fin 5 → ℝ)
    (hd : ∀ i, MetricUpper (fullSample H k h r s i) x (d i))
    (hopt : total d ≤ 2 * r + 2 * s) :
    ProjectivelyEqual x (embed H k (center h)) := by
  have hl := full_median_lower H k h r s x d hd
  have hz : d 0 = 0 := le_antisymm (by linarith) (metricUpper_nonneg (hd 0))
  refine ⟨x 1 - embed H k (center h) 1, ?_⟩
  intro i
  have hi := hd 0 i 1
  have h1 := hd 0 1 i
  norm_num [fullSample, sample] at hi h1
  rw [hz] at hi h1
  linarith

theorem full_fit_lower {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r)
    (H k : ℝ) (u v : Dissimilarity) (z : Fin 5 → Dissimilarity) (d : Fin 5 → ℝ)
    (hz : ∀ i, OnFullSegment u v (z i))
    (hd : ∀ i, MetricUpper (fullSample H k h r s i) (z i) (d i)) :
    h ≤ total d := by
  have hfit := fit_lower (s := s) hh hr (project k u) (project k v)
    (fun i => project k (z i)) (fun i => project_segment (hz i) k)
  have hb (i : Fin 5) : dist (sample h r s i) (project k (z i)) ≤ d i := by
    simpa only [fullSample, project_embed] using project_distance_le (hd i) k
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  have h4 := hb 4
  unfold fitLoss total at *
  linarith

theorem full_centered_fit_lower {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r) (hs : h ≤ s)
    (H k : ℝ) (u v : Dissimilarity) (z : Fin 5 → Dissimilarity) (d : Fin 5 → ℝ)
    (hz : ∀ i, OnFullSegment u v (z i))
    (hd : ∀ i, MetricUpper (fullSample H k h r s i) (z i) (d i))
    (hc : OnFullSegment u v (embed H k (center h))) :
    2 * h ≤ total d := by
  have hc' : OnSegment (project k u) (project k v) (center h) := by
    simpa only [project_embed] using project_segment hc k
  have hfit := centered_fit_lower hh hr hs (project k u) (project k v)
    (fun i => project k (z i)) (fun i => project_segment (hz i) k) hc'
  have hb (i : Fin 5) : dist (sample h r s i) (project k (z i)) ≤ d i := by
    simpa only [fullSample, project_embed] using project_distance_le (hd i) k
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  have h4 := hb 4
  unfold fitLoss total at *
  linarith

theorem full_best_fit_attained {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r) (hrs : r ≤ s)
    (H k : ℝ) :
    (∀ i, OnFullSegment (embed H k (down s)) (embed H k (left s))
      (embed H k (bestFit r s i))) ∧
    (∀ i, MetricUpper (fullSample H k h r s i) (embed H k (bestFit r s i))
      ((![h, 0, 0, 0, 0] : Fin 5 → ℝ) i)) ∧
    total (![h, 0, 0, 0, 0] : Fin 5 → ℝ) = h := by
  refine ⟨fun i => embed_segment (bestFit_on_segment hh hr hrs i) H k, ?_, ?_⟩
  · intro i
    apply (embed_metricUpper _ _ _ _ _).mpr
    exact le_of_eq (bestFit_distances hh i)
  · simp [total]

theorem full_centered_fit_attained {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r) (hrs : r ≤ s)
    (H k : ℝ) :
    (∀ i, OnFullSegment (embed H k (down s)) (embed H k (-s, -h))
      (embed H k (centeredFit h r s i))) ∧
    OnFullSegment (embed H k (down s)) (embed H k (-s, -h)) (embed H k (center h)) ∧
    (∀ i, MetricUpper (fullSample H k h r s i) (embed H k (centeredFit h r s i))
      ((![0, 0, 0, h, h] : Fin 5 → ℝ) i)) ∧
    total (![0, 0, 0, h, h] : Fin 5 → ℝ) = 2 * h := by
  refine ⟨fun i => embed_segment (centeredFit_on_segment hh hr hrs i) H k, ?_, ?_, ?_⟩
  · simpa [centeredFit] using embed_segment (centeredFit_on_segment hh hr hrs (0 : Fin 5)) H k
  · intro i
    apply (embed_metricUpper _ _ _ _ _).mpr
    exact le_of_eq (centeredFit_distances hh i)
  · simp [total]
    <;> ring

/-- No globally optimal segment can contain the unique median, even with unrestricted ambient endpoints. -/
theorem no_optimal_segment_contains_median {h r s : ℝ} (hh : 0 < h) (hr : h ≤ r) (hs : h ≤ s)
    (H k : ℝ) (u v : Dissimilarity) (z : Fin 5 → Dissimilarity) (d : Fin 5 → ℝ)
    (hz : ∀ i, OnFullSegment u v (z i))
    (hd : ∀ i, MetricUpper (fullSample H k h r s i) (z i) (d i))
    (hopt : total d ≤ h) :
    ¬ OnFullSegment u v (embed H k (center h)) := by
  intro hc
  have hlow := full_centered_fit_lower (le_of_lt hh) hr hs H k u v z d hz hd hc
  linarith

end MedianObstruction
