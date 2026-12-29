module
public import SnpOracleNoise.Cap
public import SnpOracleNoise.Testing
public import SnpOracleNoise.Signs
public import SnpOracleNoise.Calibrate
public import SnpOracleNoise.Finite
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SnpOracleNoise
open Finset Filter
open scoped Classical

theorem no_positive_cap (eta : ℝ) (he : 0 < eta) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1/2 ∧
      admissibleOracle eta (resetFalse false t) ∧
      admissibleOracle eta (resetFalse true t) ∧
      ∀ (k : ℕ) (test : (Fin k → Observation) → Bool → ℝ), randomizedTest test →
        1/2 ≤ max (testError false (observedMass false t 0 (resetFalse false t)) test)
          (testError true (observedMass true t 0 (resetFalse true t)) test) := by
  obtain ⟨t,ht,hu,hf,hg,e⟩ := arbitrarily_small_noise (min eta 1) (lt_min he one_pos)
  have hp := observed_law false t 0 ht (by linarith) le_rfl (by norm_num)
    (resetFalse false t) (fun x => ⟨(hf x).1, (hf x).2.trans (min_le_right _ _)⟩)
  refine ⟨t,ht,hu,fun x => ⟨(hf x).1,(hf x).2.trans (min_le_left _ _)⟩,
    fun x => ⟨(hg x).1,(hg x).2.trans (min_le_left _ _)⟩,?_⟩
  intro k test htest
  rw [← e]
  simpa [tv] using testing_overlap hp.1 hp.1 hp.2 hp.2 test htest

theorem finite_branch_risk (tau eta : ℝ) (ht : 0 < tau) (ht' : tau ≤ 1/2)
    (he₁ : eta ≤ 1) (he : distinguishingMass tau < eta) :
    ∃ lambda₀ : ℝ, 0 < lambda₀ ∧ lambda₀ ≤ 1 ∧
      ∀ lambda : ℝ, 0 < lambda → lambda < lambda₀ →
        ∃ f g : Pattern → ℝ, admissibleOracle eta f ∧ admissibleOracle eta g ∧
        ∀ (k : ℕ) (test : (Fin k → Observation) → Bool → ℝ), randomizedTest test →
          (1 - (1 - (1-tau)^2) * (3/8) * lambda^2 * (3-lambda^2))^k / 2 ≤
            max (testError false (observedMass false tau lambda f) test)
              (testError true (observedMass true tau lambda g) test) := by
  obtain ⟨s,hs,hu,b⟩ := finite_branch_exact tau eta ht ht' he₁ he
  refine ⟨s,hs,hu,?_⟩
  intro l hl h
  obtain ⟨f,g,hf,hg,e⟩ := b l hl h
  refine ⟨f,g,hf,hg,?_⟩
  intro k test htst
  have p := observed_law false tau l ht (by linarith) hl.le (h.trans_le hu)
    f (fun x => ⟨(hf x).1,(hf x).2.trans he₁⟩)
  have q := observed_law true tau l ht (by linarith) hl.le (h.trans_le hu)
    g (fun x => ⟨(hg x).1,(hg x).2.trans he₁⟩)
  rw [← e]
  exact testing_overlap p.1 q.1 p.2 q.2 test htst

end SnpOracleNoise
