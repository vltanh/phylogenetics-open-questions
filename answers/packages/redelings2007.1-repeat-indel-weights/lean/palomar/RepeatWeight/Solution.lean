-- Draft Solution. Eight proofs are unfinished.
import RepeatWeight.Defs

open scoped BigOperators
open RepeatWeight

namespace RepeatWeightChallenge
noncomputable section

theorem split_probabilities {X : Type*} [Fintype X] [DecidableEq X]
    (pi : X → ℝ) (hpi : PositiveLaw pi) (u v : ℝ)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (s t : Split) (hst : s ≠ t) (x : Fin 4 → X) (hs : PatternMatches s x) :
    let p := pi (x s.cherries.1.1)
    let q := pi (x s.cherries.2.1)
    patternProbability pi u v t x = wrongProbability p q u v ∧
      patternProbability pi u v s x - patternProbability pi u v t x =
        matchedExcess p q u v ∧
      0 < wrongProbability p q u v ∧ 0 < matchedExcess p q u v := by
  sorry

theorem binary_weighted_vote {J : Type*} [Fintype J]
    (p u v : J → ℝ) (x : J → Fin 4 → Bool)
    (hp : ∀ j, p j ∈ Set.Ioo (0 : ℝ) 1)
    (hu : ∀ j, u j ∈ Set.Ioo (0 : ℝ) 1)
    (hv : ∀ j, v j ∈ Set.Ioo (0 : ℝ) 1) :
    open Classical in
    ∃ c : ℝ, ∀ s : Split,
      (∑ j, Real.log (patternProbability (binaryPi (p j)) (u j) (v j) s (x j))) =
        c + ∑ j, if PatternMatches s (x j) then binaryWeight (p j) (u j) (v j) else 0 := by
  sorry

theorem ascertainment_mass (p u v : ℝ) (s t : Split) :
    open Classical in
    ∑ x ∈ (Finset.univ : Finset (Fin 4 → Bool)).filter (fun x => ∃ r, PatternMatches r x),
      patternProbability (binaryPi p) u v s x =
    ∑ x ∈ (Finset.univ : Finset (Fin 4 → Bool)).filter (fun x => ∃ r, PatternMatches r x),
      patternProbability (binaryPi p) u v t x := by
  sorry

theorem symmetric_weight (a b lam : ℝ) (ha : 0 < a) (hb : 0 < b) (hlam : 0 < lam) :
    timeWeight (1 / 2) a b lam =
      Real.log (1 + (1 - Real.exp (-lam * b)) / (Real.sinh (lam * a))^2) := by
  sorry

theorem symmetric_rate_comparison (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 1 < c) :
    let w := timeWeight (1 / 2) a b
    StrictAntiOn w (Set.Ioi 0) ∧
      Filter.Tendsto w (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
      Filter.Tendsto w Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun lam => w (c * lam) / w lam) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      Filter.Tendsto (fun lam => w (c * lam) / w lam) Filter.atTop (nhds 0) := by
  sorry

theorem stationary_threshold (p a : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 < a) :
    (∃! z : ℝ, z ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ thresholdPolynomial z = 0) ∧
    ∀ z : ℝ, z ∈ Set.Ioo (0 : ℝ) (1 / 2) → thresholdPolynomial z = 0 →
      (StrictAntiOn (timeWeight p a a) (Set.Ioi 0) ↔ thresholdValue z ≤ p * (1 - p)) ∧
      (p * (1 - p) < thresholdValue z →
        ∃ l h : ℝ, 0 < l ∧ l < h ∧ StrictMonoOn (timeWeight p a a) (Set.Ioo l h)) := by
  sorry

theorem skew_counterexample :
    binaryRatio (1 / 1000) (1 / 3) (1 / 3) = 1385989 / 260989 ∧
      binaryRatio (1 / 1000) (1 / 4) (1 / 4) = 602741 / 102741 ∧
      timeWeight (1 / 1000) 1 1 (Real.log 3) < timeWeight (1 / 1000) 1 1 (Real.log 4) := by
  sorry

theorem binary_tv_optimal_rate (p a b : ℝ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 < a) (hb : 0 < b)
    (s t : Split) (hst : s ≠ t) :
    let D := fun lam => binaryTV p (Real.exp (-lam * a)) (Real.exp (-lam * b)) s t
    0 < optimalTVRate a b ∧ ∀ lam : ℝ, 0 < lam →
      D lam = 2 * p * (1 - p) * Real.exp (-2 * lam * a) * (1 - Real.exp (-lam * b)) ∧
      (lam ≠ optimalTVRate a b → D lam < D (optimalTVRate a b)) := by
  sorry

end
end RepeatWeightChallenge
