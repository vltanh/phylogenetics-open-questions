import UncertaintyPooling.Sharp

namespace UncertaintyPooling

noncomputable section

theorem atomic_moment_record {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (p : AtomicLaw A R) :
    ∃ m : Moments R, m.first = atomicFirst p ∧ m.second = atomicSecond p := by
  refine ⟨{
    first := atomicFirst p
    second := atomicSecond p
    nonneg := atomic_first_nonneg p
    sq_le := (atomic_moment_feasible p).1
    zero_second := (atomic_moment_feasible p).2 }, rfl, rfl⟩

theorem atomic_risk_matches {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (p : AtomicLaw A R) (m : Moments R)
    (hfirst : m.first = atomicFirst p) (hsecond : m.second = atomicSecond p)
    (j : R) (r : ℝ) : atomicRisk p j r = risk m j r := by
  rw [atomic_risk_formula]
  simp only [risk, hfirst, hsecond]

theorem mean_risk_value {R : Type*} [Fintype R]
    {m : Moments R} {j : R} {r : ℝ} (hm : MeanAt m j r) :
    risk m j r = m.second - r ^ 2 := by
  by_cases hr : r = 0
  · simp [risk, hr]
  · have hp : 0 < r := lt_of_le_of_ne hm.1 (Ne.symm hr)
    have hf := hm.2.2 hp
    simp only [risk, hf]
    ring

theorem atomic_summary_iff_compatible {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (s : Study R) (p : AtomicLaw A R) (m : Moments R)
    (hfirst : m.first = atomicFirst p) (hsecond : m.second = atomicSecond p) :
    AtomicSummary s p ↔ Compatible s m := by
  have heq := atomic_risk_matches p m hfirst hsecond
  constructor
  · rintro ⟨hmin, hvar⟩
    have hm : MeanAt m s.ray s.radius :=
      (mean_iff_risk_minimum m s.ray s.radius s.radius_nonneg).mpr (by
        intro k t ht
        simpa only [heq] using hmin k t ht)
    have hv := mean_risk_value hm
    rw [heq] at hvar
    exact ⟨hm, by linarith⟩
  · intro hm
    refine ⟨?_, ?_⟩
    · intro k t ht
      rw [heq, heq]
      exact (mean_iff_risk_minimum m s.ray s.radius s.radius_nonneg).mp hm.1 k t ht
    · rw [heq]
      exact summary_risk_value hm

theorem atomic_pool_mean_iff_score {I A R : Type*}
    [Fintype I] [Fintype A] [Fintype R] [DecidableEq R]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hnorm : ∑ i, w i = 1)
    (p : I → AtomicLaw A R) (m : I → Moments R)
    (hfirst : ∀ i, (m i).first = atomicFirst (p i))
    (hsecond : ∀ i, (m i).second = atomicSecond (p i)) (j : R) (r : ℝ) :
    AtomicPoolMean w p j r ↔ MeanScore (poolScore w m) j r := by
  have heq : ∀ k t, atomicPooledRisk w p k t =
      (∑ i, w i * (m i).second) + t ^ 2 - 2 * t * poolScore w m k := by
    intro k t
    have hh : atomicPooledRisk w p k t = pooledRisk w m k t := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [atomic_risk_matches (p i) (m i) (hfirst i) (hsecond i)]
    rw [hh, pooled_risk_formula hnorm]
  constructor
  · rintro ⟨hr, hmin⟩
    apply minimizes_mean_score hr
    intro k t ht
    simpa only [heq] using hmin k t ht
  · intro hm
    refine ⟨hm.1, ?_⟩
    intro k t ht
    rw [heq, heq]
    exact mean_score_minimizes (pool_score_valid hw m) hm _ k t ht

/-- Headline theorem for actual finite probability laws and the normalized
pooled squared-distance risk. Extremizers need at most |R|+1 atoms per study. -/
theorem sharp_atomic_identification {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R]
    (many : 3 ≤ Fintype.card R) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hnorm : ∑ i, w i = 1) (s : I → Study R) (j : R)
    (win : 0 < upperPool w s j) (t : ℝ) :
    (∃ p : I → AtomicLaw (Option R) R,
      (∀ i, AtomicSummary (s i) (p i)) ∧ AtomicPoolMean w p j t) ↔
      max 0 (lowerPool w s j) ≤ t ∧ t ≤ upperPool w s j := by
  classical
  constructor
  · rintro ⟨p, hp, ht⟩
    choose m hm1 hm2 using fun i => atomic_moment_record (p i)
    have hc : ∀ i, Compatible (s i) (m i) := fun i =>
      (atomic_summary_iff_compatible (s i) (p i) (m i) (hm1 i) (hm2 i)).mp (hp i)
    have hs := (atomic_pool_mean_iff_score hw hnorm p m hm1 hm2 j t).mp ht
    exact (sharp_identification_interval many hw s j win t).mp ⟨m, hc, hs⟩
  · intro h
    rcases (sharp_identification_interval many hw s j win t).mpr h with ⟨m, hm, ht⟩
    choose p hp1 hp2 using fun i => realize_moments (s i).ray (m i)
    have heq1 : ∀ i, (m i).first = atomicFirst (p i) := fun i => (hp1 i).symm
    have heq2 : ∀ i, (m i).second = atomicSecond (p i) := fun i => (hp2 i).symm
    refine ⟨p, ?_, ?_⟩
    · intro i
      exact (atomic_summary_iff_compatible (s i) (p i) (m i) (heq1 i) (heq2 i)).mpr (hm i)
    · exact (atomic_pool_mean_iff_score hw hnorm p m heq1 heq2 j t).mpr ht

/-- Necessity applies to arbitrary finite input support, not just the canonical
small-support extremizers used by the existence theorem. -/
theorem arbitrary_atomic_bounds {I A R : Type*}
    [Fintype I] [Fintype A] [Fintype R] [DecidableEq R]
    (many : 3 ≤ Fintype.card R) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hnorm : ∑ i, w i = 1) (s : I → Study R) (p : I → AtomicLaw A R)
    (hp : ∀ i, AtomicSummary (s i) (p i)) (j : R)
    (win : 0 < upperPool w s j) (t : ℝ) (ht : AtomicPoolMean w p j t) :
    max 0 (lowerPool w s j) ≤ t ∧ t ≤ upperPool w s j := by
  classical
  choose m hm1 hm2 using fun i => atomic_moment_record (p i)
  have hc : ∀ i, Compatible (s i) (m i) := fun i =>
    (atomic_summary_iff_compatible (s i) (p i) (m i) (hm1 i) (hm2 i)).mp (hp i)
  have hs := (atomic_pool_mean_iff_score hw hnorm p m hm1 hm2 j t).mp ht
  exact (sharp_identification_interval many hw s j win t).mp ⟨m, hc, hs⟩

/-- The no-ray-flip conclusion also holds for actual finite input laws. -/
theorem atomic_no_ray_flip {I A R : Type*}
    [Fintype I] [Fintype A] [Fintype R] [DecidableEq R]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hnorm : ∑ i, w i = 1)
    {s : I → Study R} (p : I → AtomicLaw A R)
    (hp : ∀ i, AtomicSummary (s i) (p i)) {j k : R}
    (win : 0 < upperPool w s j) {t : ℝ} (ht : AtomicPoolMean w p k t) :
    t = 0 ∨ k = j := by
  classical
  choose m hm1 hm2 using fun i => atomic_moment_record (p i)
  have hc : ∀ i, Compatible (s i) (m i) := fun i =>
    (atomic_summary_iff_compatible (s i) (p i) (m i) (hm1 i) (hm2 i)).mp (hp i)
  have hs := (atomic_pool_mean_iff_score hw hnorm p m hm1 hm2 k t).mp ht
  exact no_ray_flip hw hc win hs

/-- If all upper scores are nonpositive, the origin is the only pooled
point minimizing the actual normalized squared-distance risk. -/
theorem atomic_origin_identified {I A R : Type*}
    [Fintype I] [Fintype A] [Fintype R] [DecidableEq R]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hnorm : ∑ i, w i = 1)
    {s : I → Study R} (p : I → AtomicLaw A R)
    (hp : ∀ i, AtomicSummary (s i) (p i))
    (flat : ∀ j, upperPool w s j ≤ 0) (j : R) :
    AtomicPoolMean w p j 0 ∧ ∀ k t, AtomicPoolMean w p k t → t = 0 := by
  classical
  choose m hm1 hm2 using fun i => atomic_moment_record (p i)
  have hc : ∀ i, Compatible (s i) (m i) := fun i =>
    (atomic_summary_iff_compatible (s i) (p i) (m i) (hm1 i) (hm2 i)).mp (hp i)
  constructor
  · exact (atomic_pool_mean_iff_score hw hnorm p m hm1 hm2 j 0).mpr
      (origin_is_identified hw hc flat j)
  · intro k t ht
    have hs := (atomic_pool_mean_iff_score hw hnorm p m hm1 hm2 k t).mp ht
    by_contra hn
    have hpos : 0 < t := lt_of_le_of_ne hs.1 (Ne.symm hn)
    have heq := hs.2.2 hpos
    have hupper := (pooled_score_bounds hw hc k).2
    have hflat := flat k
    linarith

end

end UncertaintyPooling
