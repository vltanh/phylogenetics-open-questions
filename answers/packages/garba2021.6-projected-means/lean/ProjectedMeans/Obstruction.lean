import ProjectedMeans.Calculus

namespace ProjectedMeans

/-- Strict rearrangement excludes the opposite quartet branch. -/
theorem rearrangement_identity (u v w x z : ℝ) :
    spectralScore u v w x x z - spectralScore u v w z x x =
      2 * (Real.log (1 - 2 * x + z) - Real.log (1 - z)) * (v - w) := by
  have h₀ : 1 + x + x + z = 1 + z + x + x := by ring
  have h₁ : 1 + x - x - z = 1 - z := by ring
  have h₂ : 1 - x + x - z = 1 - z := by ring
  have h₃ : 1 - x - x + z = 1 - 2 * x + z := by ring
  have h₄ : 1 + z - x - x = 1 - 2 * x + z := by ring
  have h₅ : 1 - z + x - x = 1 - z := by ring
  have h₆ : 1 - z - x + x = 1 - z := by ring
  simp only [spectralScore, h₀, h₁, h₂, h₃, h₄, h₅, h₆]
  ring

theorem opposite_branch_strict {score : Quad → ℝ} {u v w x z : ℝ}
    (hc : CompatibleScore score u v w) (hgap : w < v)
    (hx : 0 ≤ x) (hxz : x < z) (hz : z < 1) :
    score (pattern z x x) < score (pattern x x z) := by
  have hpreferred : WaldQuad (pattern z x x) := pattern_wald hx hxz.le hz
  have hopposite : WaldQuad (pattern x x z) := by
    simpa only [rotate, pattern] using rotate_wald hpreferred
  rw [hc.spectral_eq z x x hpreferred, hc.spectral_eq x x z hopposite]
  have hlog : Real.log (1 - z) < Real.log (1 - 2 * x + z) :=
    Real.log_lt_log (by linarith) (by linarith)
  have hp : 0 < 2 * (Real.log (1 - 2 * x + z) - Real.log (1 - z)) * (v - w) :=
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr hlog)) (sub_pos.mpr hgap)
  have hi := rearrangement_identity u v w x z
  linarith

theorem fixed_minimizer_impossible {score : Quad → ℝ} {u v w : ℝ}
    (hc : CompatibleScore score u v w)
    (hgap : w < v) (hzero : 2 * v + w < 3 * u)
    {q : Quad} (h₁ : flip₁ q = q) (h₂ : flip₂ q = q) (he : exchange q = q) :
    ¬ IsMinimizer score q := by
  intro hm
  have hform := fixed_form h₁ h₂ he
  have hpattern : WaldQuad (pattern q.ab q.ab q.ad) := hform ▸ hm.1
  obtain ⟨hx, hxz, hz⟩ := fixed_pattern_bounds hpattern
  by_cases heq : q.ab = q.ad
  · have hstar : q = pattern q.ab q.ab q.ab := by simpa only [← heq] using hform
    have hmstar : IsMinimizer score (pattern q.ab q.ab q.ab) := hstar ▸ hm
    exact star_no_minimum hc hgap hzero hx (by simpa only [← heq] using hz) hmstar
  · have hlt : q.ab < q.ad := lt_of_le_of_ne hxz heq
    have hbetter := opposite_branch_strict hc hgap hx hlt hz
    have hmin := hm.2 (pattern q.ad q.ab q.ab) (pattern_wald hx hxz hz)
    rw [hform] at hmin
    exact (not_lt_of_ge hmin) hbetter

theorem minimizer_flip₁ {score : Quad → ℝ} {u v w : ℝ}
    (hc : CompatibleScore score u v w) {q : Quad} (hm : IsMinimizer score q) :
    IsMinimizer score (flip₁ q) := by
  refine ⟨flip₁_wald hm.1, ?_⟩
  intro r hr
  rw [hc.flip₁_eq]
  exact hm.2 r hr

theorem minimizer_flip₂ {score : Quad → ℝ} {u v w : ℝ}
    (hc : CompatibleScore score u v w) {q : Quad} (hm : IsMinimizer score q) :
    IsMinimizer score (flip₂ q) := by
  refine ⟨flip₂_wald hm.1, ?_⟩
  intro r hr
  rw [hc.flip₂_eq]
  exact hm.2 r hr

theorem minimizer_exchange {score : Quad → ℝ} {u v w : ℝ}
    (hc : CompatibleScore score u v w) {q : Quad} (hm : IsMinimizer score q) :
    IsMinimizer score (exchange q) := by
  refine ⟨exchange_wald hm.1, ?_⟩
  intro r hr
  rw [hc.exchange_eq]
  exact hm.2 r hr

/-- Every minimizer has a distinct minimizer among the three stated relabellings. -/
theorem distinct_relabelled_minimizer {score : Quad → ℝ} {u v w : ℝ}
    (hc : CompatibleScore score u v w)
    (hgap : w < v) (hzero : 2 * v + w < 3 * u)
    {q : Quad} (hm : IsMinimizer score q) :
    ∃ r, IsMinimizer score r ∧ r ≠ q ∧
      (r = flip₁ q ∨ r = flip₂ q ∨ r = exchange q) := by
  classical
  by_cases h₁ : flip₁ q = q
  · by_cases h₂ : flip₂ q = q
    · by_cases he : exchange q = q
      · exact False.elim (fixed_minimizer_impossible hc hgap hzero h₁ h₂ he hm)
      · exact ⟨exchange q, minimizer_exchange hc hm, he, Or.inr (Or.inr rfl)⟩
    · exact ⟨flip₂ q, minimizer_flip₂ hc hm, h₂, Or.inr (Or.inl rfl)⟩
  · exact ⟨flip₁ q, minimizer_flip₁ hc hm, h₁, Or.inl rfl⟩

/-- No existence is assumed in the score interface; this applies to each
minimizer that exists. -/
theorem distinct_minimizer {score : Quad → ℝ} {u v w : ℝ}
    (hc : CompatibleScore score u v w)
    (hgap : w < v) (hzero : 2 * v + w < 3 * u)
    {q : Quad} (hm : IsMinimizer score q) :
    ∃ r, IsMinimizer score r ∧ r ≠ q := by
  obtain ⟨r, hr, hne, _⟩ := distinct_relabelled_minimizer hc hgap hzero hm
  exact ⟨r, hr, hne⟩

theorem no_unique_minimizer {score : Quad → ℝ} {u v w : ℝ}
    (hc : CompatibleScore score u v w)
    (hgap : w < v) (hzero : 2 * v + w < 3 * u) :
    ¬ ∃! q, IsMinimizer score q := by
  rintro ⟨q, hq, hu⟩
  obtain ⟨r, hr, hne⟩ := distinct_minimizer hc hgap hzero hq
  exact hne (hu r hr)

/-- Any selection of a minimizer must break a symmetry of the sample. -/
theorem selection_breaks_symmetry {score : Quad → ℝ} {u v w : ℝ}
    (hc : CompatibleScore score u v w)
    (hgap : w < v) (hzero : 2 * v + w < 3 * u)
    {q : Quad} (hm : IsMinimizer score q) :
    flip₁ q ≠ q ∨ flip₂ q ≠ q ∨ exchange q ≠ q := by
  classical
  by_contra h
  push_neg at h
  exact fixed_minimizer_impossible hc hgap hzero h.1 h.2.1 h.2.2 hm

end ProjectedMeans
