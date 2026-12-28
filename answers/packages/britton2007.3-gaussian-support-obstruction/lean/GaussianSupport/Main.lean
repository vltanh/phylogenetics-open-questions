import GaussianSupport.Model
import GaussianSupport.Peaks
import GaussianSupport.Integrals
import GaussianSupport.Obstruction
import GaussianSupport.Family

noncomputable section
open scoped BigOperators

namespace GaussianSupport

theorem same_unique_best (t : Topology) (ht : t ≠ 0) :
    peak t < peak 0 ∧ evidence t < evidence 0 := by
  fin_cases t
  · exact (ht rfl).elim
  · rw [evidence_exact, evidence_exact]
    norm_num [peak, peak₀, peak₁, mass₀, mass₁]
  · rw [evidence_exact, evidence_exact]
    norm_num [peak, peak₀, peak₁, mass₀, mass₁]

theorem profile_support_exact :
    profileSupport 0 = (86812553324672 : ℝ) / 109689345779633 := by
  norm_num [profileSupport, peak, peak₀, peak₁, Fin.sum_univ_succ]

theorem posterior_support_exact :
    posteriorSupport 0 =
      (109509891155668802086029 : ℝ) / 141408284919918224959117 := by
  simp_rw [posteriorSupport, evidence_exact]
  norm_num [mass₀, mass₁, Fin.sum_univ_succ]

/-- Exact reversal of the normalized profile-to-marginal comparison. -/
theorem support_reversal : posteriorSupport 0 < profileSupport 0 := by
  rw [profile_support_exact, posterior_support_exact]
  norm_num

/-- The reversal exceeds 17/1000, so it is not a rounding or tied-topology artifact. -/
theorem gap_lower_bound : (17 : ℝ) / 1000 < profileSupport 0 - posteriorSupport 0 := by
  rw [profile_support_exact, posterior_support_exact]
  norm_num

theorem normalized_mass_reversal : mass₀ / peak₀ < mass₁ / peak₁ := by
  norm_num [mass₀, mass₁, peak₀, peak₁]

end GaussianSupport
