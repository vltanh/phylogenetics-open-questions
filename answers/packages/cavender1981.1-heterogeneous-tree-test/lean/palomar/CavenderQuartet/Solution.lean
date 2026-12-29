module

public import CavenderQuartet.Main

@[expose] public section

namespace CavenderQuartetChallenge

open CavenderQuartet
open scoped BigOperators

/-- Lemma 1. The two cherry moments of the tree bound its fourth moment. -/
theorem tree_cherry_bounds (s : Split) (p : Fin 4 → ℝ) (t : ℝ)
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    respectsSplit s (moments (treeLaw s p t)) := by
  exact CavenderQuartet.tree_cherry_bounds s p t hp ht

/-- Lemma 1. The displayed-tree mixture yields the seven stated moments. -/
theorem cycle_moments (z : CycleParameters) :
    moments (cycleLaw z) = cycleMomentFormula z := by
  exact CavenderQuartet.cycle_moments z

/-- Theorem 2. A finite mixture of branch regimes on a common topology retains the bounds. -/
theorem mixture_null {m : ℕ} (s : Split) (weights : Fin m → ℝ) (regimes : Fin m → Law)
    (hnonneg : ∀ j, 0 ≤ weights j)
    (hc : ∀ j, respectsSplit s (moments (regimes j))) :
    respectsSplit s (moments (fun x => ∑ j, weights j * regimes j x)) := by
  exact CavenderQuartet.mixture_null s weights regimes hnonneg hc

/-- Theorem 2. Averaging preserves the null inequalities for a common split. -/
theorem average_null {n : ℕ} (hn : n ≠ 0) (s : Split) (L : Fin n → Law)
    (hc : ∀ k, respectsSplit s (moments (L k))) :
    score (averageMoments L) ≤ 0 := by
  exact CavenderQuartet.average_null hn s L hc

/-- Theorem 2. A sign-moment error of at most 2η changes the score by at most 4η. -/
theorem score_error (m estimated : Moments) (eta : ℝ)
    (he : ∀ i, |estimated i - m i| ≤ 2 * eta) :
    |score estimated - score m| ≤ 4 * eta := by
  exact CavenderQuartet.score_error m estimated eta he

/-- Theorem 2. Type I and II errors under independent site laws.
The probability of an alignment is the product of its site probabilities.
Hoeffding's inequality for this finite product law is an unfinished proof step. -/
theorem finite_test {n : ℕ} (hn : 0 < n) (L : Fin n → Law) (hL : ∀ k, isLaw (L k))
    (alpha : ℝ) (ha : alpha ∈ Set.Ioo (0 : ℝ) 1) :
    ((∃ s, ∀ k, respectsSplit s (moments (L k))) →
      sampleRisk L (fun x => 4 * radius n alpha < score (empiricalMoments x)) ≤ alpha) ∧
    (0 < score (averageMoments L) →
      (32 * Real.log (14 / alpha) / (score (averageMoments L)) ^ 2 < (n : ℝ)) →
      sampleRisk L (fun x => score (empiricalMoments x) ≤ 4 * radius n alpha) ≤ alpha) := by
  exact CavenderQuartet.finite_test hn L hL alpha ha

/-- Theorem 3. An interior cycle has margin above 1/30. -/
theorem detectable_witness :
    interior detectable ∧ score (moments (cycleLaw detectable)) =
      (7181104491 : ℝ) / 200000000000 ∧
      (1 / 30 : ℝ) < score (moments (cycleLaw detectable)) := by
  exact CavenderQuartet.detectable_witness

/-- Theorem 3. Detectability holds on an open set of interior cycle parameters. -/
theorem detectable_neighborhood :
    ∃ U : Set CycleParameters, IsOpen U ∧ detectable ∈ U ∧
      ∀ z ∈ U, interior z ∧ 0 < score (moments (cycleLaw z)) := by
  exact CavenderQuartet.detectable_neighborhood

/-- Section 3. Seven moments determine a symmetric normalized site law. -/
theorem law_eq_of_moments_eq (L R : Law) (hL : isLaw L) (hR : isLaw R)
    (hLSymm : isComplementSymmetric L) (hRSymm : isComplementSymmetric R)
    (hm : moments L = moments R) : L = R := by
  exact CavenderQuartet.law_eq_of_moments_eq L R hL hR hLSymm hRSymm hm

/-- Theorem 4. The eight positive tree assignments have an invertible affine moment matrix. -/
theorem matrix_determinant :
    parameterMatrix.det = (18149023744 : ℝ) / 152587890625 := by
  exact CavenderQuartet.matrix_determinant

/-- Theorem 4. The two site laws agree at the specified overlap witness. -/
theorem overlap_witness :
    interior overlap ∧ (∀ j, 0 < overlapWeights j) ∧
      (∑ j, overlapWeights j) = 1 ∧ cycleLaw overlap = mixture overlapWeights := by
  exact CavenderQuartet.overlap_witness

/-- Theorem 4. The same eight positive tree assignments give overlap on an open set. -/
theorem overlap_neighborhood :
    ∃ U : Set CycleParameters, IsOpen U ∧ overlap ∈ U ∧
      ∀ z ∈ U, interior z ∧ ∃ w : Fin 8 → ℝ,
        (∀ j, 0 < w j) ∧ (∑ j, w j) = 1 ∧ cycleLaw z = mixture w := by
  exact CavenderQuartet.overlap_neighborhood

/-- Section 3. Identical site laws give identical risk for every fixed alignment test. -/
theorem no_power_on_overlap (n : ℕ) (b : (Fin n → Pattern) → Prop) :
    sampleRisk (fun _ => cycleLaw overlap) b = sampleRisk (fun _ => mixture overlapWeights) b := by
  exact CavenderQuartet.no_power_on_overlap n b

end CavenderQuartetChallenge
