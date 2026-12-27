module

public import ProfileWeights.Results

public section

namespace ProfileWeightsChallenge

open ProfileWeights Filter
open scoped BigOperators Topology

variable {A I R P O : Type*}

theorem criterion_thresholds (n d fixed free : ℝ) (h : d + 1 < n) :
    (aicc n d free < aicc n 0 fixed ↔ lrGain fixed free > 2 * d * n / (n - d - 1)) ∧
    (bic n d free < bic n 0 fixed ↔ lrGain fixed free > d * Real.log n) := by
  exact ProfileWeights.criterion_thresholds n d fixed free h

theorem full_count_aicc (n p d : ℝ) (h : p + d + 1 < n) (hd : 0 ≤ d) :
    aiccPenalty n (p + d) - aiccPenalty n p =
      2 * d * n * (n - 1) / ((n - p - 1) * (n - p - d - 1)) := by
  exact ProfileWeights.full_count_aicc n p d h hd

theorem path_composition [Fintype A] [DecidableEq A]
    (π : A → ℝ) (s t : ℝ) (hπ : ∑ a, π a = 1) :
    equalInput π s * equalInput π t = equalInput π (s * t) := by
  exact ProfileWeights.path_composition π s t hπ

theorem pair_law [Fintype I] [Fintype R] [LinearOrder A]
    (π : Profiles I A) (w : Weight I) (rateMass survival : R → ℝ)
    (pair : StatePair A) :
    offDiagonal (pairJoint π w rateMass survival) pair =
      2 * refresh rateMass survival * stateMass π w pair := by
  exact ProfileWeights.pair_law π w rateMass survival pair

theorem conditioned_pair_law [Fintype A] [Fintype I] [Fintype R] [LinearOrder A]
    (π : Profiles I A) (w : Weight I) (rateMass survival : R → ℝ)
    (hc : 0 < refresh rateMass survival) (hm : 0 < ∑ ab, stateMass π w ab) :
    normalizeMass (offDiagonal (pairJoint π w rateMass survival)) =
      normalizeMass (stateMass π w) := by
  exact ProfileWeights.conditioned_pair_law π w rateMass survival hc hm

theorem weight_identification [Fintype I] [LT A]
    (π : Profiles I A) (w w' : Weight I) (c c' : ℝ)
    (hw : Simplex w) (hw' : Simplex w') (hc : 0 < c) (hc' : 0 < c')
    (hM : Function.Injective (stateMass π))
    (hEq : ∀ ab, c * stateMass π w ab = c' * stateMass π w' ab) :
    w = w' ∧ c = c' := by
  exact ProfileWeights.weight_identification π w w' c c' hw hw' hc hc' hM hEq

theorem mismatch_pattern_factor [Fintype P]
    (p : ℝ) (ρ : O → ℝ) (sites : P → Option O) :
    let U := observedMismatch sites
    (∏ i, categoryMass p ρ (sites i)) =
      (1 - p) ^ (Fintype.card P - U.card) * p ^ U.card *
        ∏ i, ((sites i).map ρ).getD 1 := by
  exact ProfileWeights.mismatch_pattern_factor p ρ sites

theorem conditional_test_size [Fintype O] (ρ score : O → ℝ)
    (hρ : Simplex ρ) (level : ℝ) (hl : 0 ≤ level) :
    (by
      classical
      exact ∑ x ∈ Finset.univ.filter (fun x => upperTail ρ score x ≤ level), ρ x) ≤ level := by
  exact ProfileWeights.conditional_test_size ρ score hρ level hl

theorem fixed_nuisance_cone [Fintype I]
    (π : Profiles I A) (w₀ : Weight I) (hw₀ : Simplex w₀) (v : A → ℝ) :
    (∃ coeff : Weight I, (∀ i, 0 ≤ coeff i) ∧ v = atNull π (mixProfiles π w₀) coeff) ↔
      ∃ (t : ℝ) (w : Weight I), 0 < t ∧ Simplex w ∧
        v = fun a => t * (mixProfiles π w a - mixProfiles π w₀ a) := by
  exact ProfileWeights.fixed_nuisance_cone π w₀ hw₀ v

theorem merge_identical_profiles [Fintype I] [Fintype P] [DecidableEq P]
    (π : Profiles P A) (group : I → P) (w : Weight I) :
    mixProfiles (π ∘ group) w = mixProfiles π (aggregate group w) := by
  exact ProfileWeights.merge_identical_profiles π group w

theorem uniform_prior_power [Fintype I] (w : Weight I) :
    boundaryPower w (fun _ => 1) = ((Fintype.card I : ℝ) - 1) / 2 := by
  exact ProfileWeights.uniform_prior_power w

theorem bic_window (D signal : ℕ → ℝ) (d z b : ℝ)
    (hSig : ∀ᶠ n in atTop, 0 < signal n)
    (hD : Tendsto (fun n => centeredGain n D signal) atTop (𝓝 z))
    (hB : Tendsto (fun n => bicCenter d n signal) atTop (𝓝 b)) :
    Tendsto (fun n => (D n - d * Real.log n) / (2 * Real.sqrt (signal n)))
      atTop (𝓝 (z + b)) := by
  exact ProfileWeights.bic_window D signal d z b hSig hD hB

end ProfileWeightsChallenge
