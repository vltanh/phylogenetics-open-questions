import ProjectedMeans.Obstruction
import ProjectedMeans.Matrices

namespace ProjectedMeans

theorem sample_log_conditions {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) (ha : a < 1) :
    sampleW a < sampleV a b ∧ 2 * sampleV a b + sampleW a < 3 * sampleU a b := by
  have hw : 0 < 1 - a := by linarith
  have hV : 0 < 1 + a - 2 * b := by linarith
  have hU : 0 < 1 + a + 2 * b := by linarith
  have hgap : Real.log (1 - a) < Real.log (1 + a - 2 * b) :=
    Real.log_lt_log hw (by linarith)
  have hVU : Real.log (1 + a - 2 * b) ≤ Real.log (1 + a + 2 * b) :=
    Real.log_le_log hV (by linarith)
  have hwU : Real.log (1 - a) < Real.log (1 + a + 2 * b) :=
    Real.log_lt_log hw (by linarith)
  dsimp [sampleW, sampleV, sampleU]
  constructor <;> linarith

/-- The two matrices are genuine quartet covariances; b>0 makes them connected. -/
theorem sample_membership {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) (ha : a < 1) :
    WaldQuad (pattern a b b) ∧ WaldQuad (pattern b a b) := by
  have h₁ := pattern_wald hb hba.le ha
  exact ⟨h₁, by simpa only [sample_exchange] using exchange_wald h₁⟩

/-- The explicit two-observation spectral data never have a unique projection,
for every score with the standard invariant spectral interface. -/
theorem sample_no_unique {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) (ha : a < 1)
    {score : Quad → ℝ} (hc : CompatibleScore score (sampleU a b) (sampleV a b) (sampleW a)) :
    ¬ ∃! q, IsMinimizer score q := by
  obtain ⟨hgap, hzero⟩ := sample_log_conditions hb hba ha
  exact no_unique_minimizer hc hgap hzero

theorem sample_distinct_minimizer {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) (ha : a < 1)
    {score : Quad → ℝ} (hc : CompatibleScore score (sampleU a b) (sampleV a b) (sampleW a))
    {q : Quad} (hq : IsMinimizer score q) :
    ∃ r, IsMinimizer score r ∧ r ≠ q := by
  obtain ⟨hgap, hzero⟩ := sample_log_conditions hb hba ha
  exact distinct_minimizer hc hgap hzero hq

theorem sample_distinct_relabelled_minimizer {a b : ℝ}
    (hb : 0 ≤ b) (hba : b < a) (ha : a < 1)
    {score : Quad → ℝ} (hc : CompatibleScore score (sampleU a b) (sampleV a b) (sampleW a))
    {q : Quad} (hq : IsMinimizer score q) :
    ∃ r, IsMinimizer score r ∧ r ≠ q ∧
      (r = flip₁ q ∨ r = flip₂ q ∨ r = exchange q) := by
  obtain ⟨hgap, hzero⟩ := sample_log_conditions hb hba ha
  exact distinct_relabelled_minimizer hc hgap hzero hq

theorem resolved_positive_family {p s : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hs : 0 < s) (hs₁ : s < 1)
    {score : Quad → ℝ}
    (hc : CompatibleScore score (sampleU (p * p) (p * p * s))
      (sampleV (p * p) (p * p * s)) (sampleW (p * p))) :
    ¬ ∃! q, IsMinimizer score q := by
  obtain ⟨hb, hba, ha⟩ := positive_edge_parameters hp hp₁ hs hs₁
  exact sample_no_unique hb.le hba ha hc

end ProjectedMeans
