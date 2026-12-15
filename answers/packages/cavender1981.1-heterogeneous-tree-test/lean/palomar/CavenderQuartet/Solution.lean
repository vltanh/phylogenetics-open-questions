module
public import CavenderQuartet.Main
public section

namespace CavenderQuartetChallenge
open CavenderQuartet Finset
open scoped Classical
theorem tree_cherry_bounds (s : Split) (p : Fin 4 → ℝ) (t : ℝ)
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    respectsSplit s (moments (treeLaw s p t)) :=
  CavenderQuartet.tree_cherry_bounds s p t hp ht

theorem stationary_bounds (s : Split) (p : Fin 4 → ℝ) (m t : ℝ)
    (hp : ∀ j, p j ∈ Set.Icc (0:ℝ) 1)
    (hm : m ∈ Set.Icc (-1:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    respectsSplit s (moments (stationary s m p t)) :=
  CavenderQuartet.stationary_bounds s p m t hp hm ht

theorem stationary_law (s : Split) (p : Fin 4 → ℝ) (m t : ℝ)
    (hp : ∀ j, p j ∈ Set.Icc (0:ℝ) 1)
    (hm : m ∈ Set.Icc (-1:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    isLaw (stationary s m p t) :=
  CavenderQuartet.stationary_law s p m t hp hm ht

theorem variable_null (s : Split) (L : Law) (h : respectsSplit s (moments L))
    (hv : 0 < variableMass L) :
    isLaw L → isLaw (variableOnly L) ∧ respectsSplit s (moments (variableOnly L)) :=
  CavenderQuartet.variable_null s L h hv

theorem power_bound (rootOnly : Bool) {n : ℕ} (test : (Fin n → Pattern) → ℝ) (a : ℝ)
    (level : ∀ (z : Fin n → Pattern) (d : ℝ), d ∈ Set.Ioo (0:ℝ) 1 →
      randomizedRisk (fun i => family rootOnly (z i) d) test ≤ a)
    (alternative : (Fin n → Pattern) → ℝ) (ha : ∀ z, 0 ≤ alternative z)
    (ht : ∑ z, alternative z = 1) :
    ∑ z, alternative z * test z ≤ a :=
  CavenderQuartet.power_bound rootOnly test a level alternative ha ht

theorem cycle_moments (z : CycleParameters) :
    moments (cycleLaw z) = cycleMomentFormula z :=
  CavenderQuartet.cycle_moments z

theorem cycle_law (z : CycleParameters) (hz : interior z) : isLaw (cycleLaw z) :=
  CavenderQuartet.cycle_law z hz

theorem mixture_null {m : ℕ} (s : Split) (weights : Fin m → ℝ) (regimes : Fin m → Law)
    (hnonneg : ∀ j, 0 ≤ weights j)
    (hc : ∀ j, respectsSplit s (moments (regimes j))) :
    respectsSplit s (moments (fun x => ∑ j, weights j * regimes j x)) :=
  CavenderQuartet.mixture_null s weights regimes hnonneg hc

theorem average_null {n : ℕ} (hn : n ≠ 0) (s : Split) (L : Fin n → Law)
    (hc : ∀ k, respectsSplit s (moments (L k))) :
    score (averageMoments L) ≤ 0 :=
  CavenderQuartet.average_null hn s L hc

theorem score_error (m estimated : Moments) (eta : ℝ)
    (he : ∀ i, |estimated i - m i| ≤ 2 * eta) :
    |score estimated - score m| ≤ 4 * eta :=
  CavenderQuartet.score_error m estimated eta he

theorem finite_test {n : ℕ} (hn : 0 < n) (L : Fin n → Law) (hL : ∀ k, isLaw (L k))
    (alpha : ℝ) (ha : alpha ∈ Set.Ioo (0 : ℝ) 1) :
    ((∃ s, ∀ k, respectsSplit s (moments (L k))) →
      sampleRisk L (fun x => 4 * radius n alpha < score (empiricalMoments x)) ≤ alpha) ∧
    (0 < score (averageMoments L) →
      (32 * Real.log (14 / alpha) / (score (averageMoments L)) ^ 2 < (n : ℝ)) →
      sampleRisk L (fun x => score (empiricalMoments x) ≤ 4 * radius n alpha) ≤ alpha) :=
  CavenderQuartet.finite_test hn L hL alpha ha

theorem detectable_witness :
    interior detectable ∧ score (moments (cycleLaw detectable)) =
      (7181104491 : ℝ) / 200000000000 ∧
      (1 / 30 : ℝ) < score (moments (cycleLaw detectable)) :=
  CavenderQuartet.detectable_witness

theorem detectable_neighborhood :
    ∃ U : Set CycleParameters, IsOpen U ∧ detectable ∈ U ∧
      ∀ z ∈ U, interior z ∧ 0 < score (moments (cycleLaw z)) :=
  CavenderQuartet.detectable_neighborhood

theorem law_eq_of_moments_eq (L R : Law) (hL : isLaw L) (hR : isLaw R)
    (hLSymm : isComplementSymmetric L) (hRSymm : isComplementSymmetric R)
    (hm : moments L = moments R) : L = R :=
  CavenderQuartet.law_eq_of_moments_eq L R hL hR hLSymm hRSymm hm

theorem matrix_determinant :
    parameterMatrix.det = (18149023744 : ℝ) / 152587890625 :=
  CavenderQuartet.matrix_determinant

theorem overlap_witness :
    interior overlap ∧ (∀ j, 0 < overlapWeights j) ∧
      (∑ j, overlapWeights j) = 1 ∧ cycleLaw overlap = mixture overlapWeights :=
  CavenderQuartet.overlap_witness

theorem overlap_neighborhood :
    ∃ U : Set CycleParameters, IsOpen U ∧ overlap ∈ U ∧
      ∀ z ∈ U, interior z ∧ ∃ w : Fin 8 → ℝ,
        (∀ j, 0 < w j) ∧ (∑ j, w j) = 1 ∧ cycleLaw z = mixture w :=
  CavenderQuartet.overlap_neighborhood

theorem no_power_on_overlap (n : ℕ) (b : (Fin n → Pattern) → Prop) :
    sampleRisk (fun _ => cycleLaw overlap) b = sampleRisk (fun _ => mixture overlapWeights) b :=
  CavenderQuartet.no_power_on_overlap n b

theorem drift_law (z : Pattern) (d : ℝ) (hd : d ∈ Set.Ioo (0:ℝ) 1) :
    isLaw (drift z d) ∧ ∀ x, 0 < drift z d x :=
  CavenderQuartet.drift_law z d hd

theorem displaced_law (z : Pattern) (d : ℝ) (hd : d ∈ Set.Ioo (0:ℝ) 1) :
    isLaw (displaced z d) ∧ ∀ x, 0 < displaced z d x :=
  CavenderQuartet.displaced_law z d hd

theorem pointwise_limit (rootOnly : Bool) {n : ℕ} (test : (Fin n → Pattern) → ℝ) (a : ℝ)
    (level : ∀ (z : Fin n → Pattern) (d : ℝ), d ∈ Set.Ioo (0:ℝ) 1 →
      randomizedRisk (fun i => family rootOnly (z i) d) test ≤ a) :
    ∀ z, test z ≤ a :=
  CavenderQuartet.pointwise_limit rootOnly test a level

theorem saturated (rootOnly : Bool) {I : Type} [Finite I] (L : I → Law)
    (hL : ∀ i, isLaw (L i)) (hp : ∀ i x, 0 < L i x) :
    ∃ d ∈ Set.Ioo (0:ℝ) 1, ∀ i, ∃ w : Pattern → ℝ, (∀ z, 0 < w z) ∧
      (∑ z, w z) = 1 ∧ ∀ x, ∑ z, w z * family rootOnly z d x = L i x :=
  CavenderQuartet.saturated rootOnly L hL hp

end CavenderQuartetChallenge
