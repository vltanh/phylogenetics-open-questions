import BranchHazards.Model

open BranchHazards
open scoped BigOperators

namespace BranchHazardsChallenge

theorem hazard_probability_bounds (c t : ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    0 ≤ eventProbability c t ∧ eventProbability c t < 1 := by
  sorry

theorem no_event_subdivision (c t s : ℝ) :
    survival c (t+s) = survival c t * survival c s := by
  sorry

theorem survival_identified_by_slope (S : ℝ → ℝ) (c : ℝ)
    (unit : S 0 = 1)
    (smallTime : HasDerivWithinAt S (-c) (Set.Ici 0) 0)
    (mulTime : ∀ t s, 0 ≤ t → 0 ≤ s → S (t+s) = S t * S s) :
    ∀ t, 0 ≤ t → S t = survival c t := by
  sorry

theorem widget_count_factorization (ws : List Widget) (cI cD t : ℝ) :
    (ws.map (widgetLikelihood cI cD t)).prod =
      trialLikelihood cI (insertionCounts t ws) *
        trialLikelihood cD (deletionCounts t ws) := by
  sorry

theorem grouped_score_derivative (rows : List Trial) (legal : Feasible rows)
    (c : ℝ) (hc : 0 < c) :
    HasDerivAt (logLikelihood rows) (score rows c) c := by
  sorry

theorem positive_score_decreases (rows : List Trial) (legal : Feasible rows)
    (hasSuccess : 0 < successes rows) :
    StrictAntiOn (score rows) (Set.Ioi 0) := by
  sorry

theorem finite_unique_mle (rows : List Trial) (legal : Feasible rows)
    (hasSuccess : 0 < successes rows) (hasFailure : 0 < failureExposure rows) :
    ∃! c : ℝ, 0 < c ∧ score rows c = 0 ∧
      ∀ r : ℝ, 0 < r → logLikelihood rows r ≤ logLikelihood rows c := by
  sorry

theorem exposure_bracket (rows : List Trial) (legal : Feasible rows)
    (hasSuccess : 0 < successes rows) (hasFailure : 0 < failureExposure rows)
    (c : ℝ) (hc : 0 < c) (root : score rows c = 0) :
    successes rows / totalExposure rows < c ∧
      c < successes rows / failureExposure rows := by
  sorry

theorem maximized_annotation_ascent {H : Type} (L Lnext : H → ℝ)
    (h hnext : H) (improves : L h ≤ Lnext h)
    (nextMax : ∀ x, Lnext x ≤ Lnext hnext) :
    L h ≤ Lnext hnext := by
  sorry

theorem no_fixed_length_composition (p G : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (p0 : p 0 = 0) (smallTime : HasDerivWithinAt p a (Set.Ici 0) 0)
    (pRange : ∀ t, 0 ≤ t → p t ∈ Set.Icc 0 1)
    (mass : ∀ z ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ G z ∧ G z < 1)
    (G1 : G 1 = 1) (continuousPGF : ContinuousOn G (Set.Icc 0 1))
    (smoothPGF : DifferentiableOn ℝ G (Set.Ioo 0 1)) :
    ¬ ∀ t s z, 0 ≤ t → 0 ≤ s → z ∈ Set.Ioo (0 : ℝ) 1 →
      fixedPGF p G (t+s) z = fixedPGF p G s (fixedPGF p G t z) := by
  sorry

theorem bounded_widget_composition_defect (first second direct : ℕ → ℕ → ℚ)
    (k : ℕ) (positive : 0 < k)
    (firstMass : 0 < first 0 k) (secondMass : 0 < second k (2*k))
    (nonnegative : ∀ j, 0 ≤ first 0 j * second j (2*k))
    (directAbsent : direct 0 (2*k) = 0) :
    direct 0 (2*k) <
      ∑ j ∈ Finset.range (2*k+1), first 0 j * second j (2*k) := by
  sorry

theorem birth_pgf_composes (u v z : ℝ)
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) (hz : z ∈ Set.Ioo 0 1) :
    birthPGF (u*v) z = birthPGF u (birthPGF v z) := by
  sorry

theorem birth_kernel_composes (u v : ℚ) (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1)
    (n m : ℕ) :
    birthKernel (u*v) n m =
      ∑ k ∈ Finset.range (m+1), birthKernel u n k * birthKernel v k m := by
  sorry

theorem death_kernel_composes (u v : ℚ) (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1)
    (n m : ℕ) :
    deathKernel (u*v) n m =
      ∑ k ∈ Finset.range (n+1), deathKernel u n k * deathKernel v k m := by
  sorry

end BranchHazardsChallenge
