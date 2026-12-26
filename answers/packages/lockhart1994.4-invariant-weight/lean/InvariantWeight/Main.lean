import InvariantWeight.Defs

open InvariantWeight
open scoped BigOperators Matrix

namespace InvariantWeightChallenge

theorem equal_input_retention_and_determinant {k : ℕ} (π : Fin k → ℝ)
    (hπ : ∑ a, π a = 1) (c q r : ℝ) :
    transition π q * transition π r = transition π (q * r) ∧
    Matrix.det (pairMatrix π (mix c q)) = (∏ a, π a) * (mix c q) ^ (k - 1) ∧
    ∑ a, pairMatrix π (mix c q) a a =
      (∑ a, π a ^ 2) + (1 - ∑ a, π a ^ 2) * mix c q := by
  sorry

theorem centered_all_site_underestimation (c q : ℝ) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    -Real.log (mix c q) < (1 - c) * (-Real.log q) := by
  sorry

theorem two_composition_pair_entries {k : ℕ} (π ν : Fin k → ℝ) (hπ : probabilityVector π)
    (t q : ℝ) :
    (∀ a b, a ≠ b → twoCompositionPair π ν t q a b = (1 - mix t q) * π a * π b) ∧
    (∀ a, ∑ b, twoCompositionPair π ν t q a b = (1 - t) * π a + t * ν a) := by
  sorry

theorem off_diagonal_identifies_variable_composition {k : ℕ} (states : 3 ≤ k)
    (π π' : Fin k → ℝ) (hπ : probabilityVector π) (hπ' : probabilityVector π')
    (posπ : ∀ a, 0 < π a) (posπ' : ∀ a, 0 < π' a)
    (u u' : ℝ) (hu : 0 < u) (hu' : 0 < u')
    (off : ∀ a b, a ≠ b → u * π a * π b = u' * π' a * π' b) :
    π = π' ∧ u = u' := by
  sorry

theorem admissible_invariable_composition {k : ℕ} (μ π : Fin k → ℝ)
    (hμ : probabilityVector μ) (hπ : probabilityVector π) (t : ℝ)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    (∀ a, (1 - t) * π a ≤ μ a) ↔
      ∃ ν : Fin k → ℝ, probabilityVector ν ∧ ∀ a, μ a = (1 - t) * π a + t * ν a := by
  sorry

theorem exact_compatibility {X : Type*} [Fintype X] [DecidableEq X]
    (s : Retentions X) (t : ℝ) :
    affineFits s.value t ↔ massDomain s.value t ∧ hasTree (corrected s.value t) := by
  sorry

theorem interval_or_finite {X : Type*} [Fintype X] (s : Retentions X) :
    let fitted := {t : ℝ | affineFits s.value t}
    fitted.OrdConnected ∨ ∃ points : Finset ℝ, points.card ≤ 3 ∧ fitted = (points : Set ℝ) := by
  sorry

theorem cherry_equations (T : FiveShape) (θ : Parameters) (a b i j k : Fin 5)
    (hCherry : T.Cherry a b) (distinct : [a, b, i, j, k].Nodup) :
    rowDifference (observed T θ) a b i j k = 0 ∧
    numerator (observed T θ) a b i j = θ 7 * slope (observed T θ) a b i j := by
  sorry

theorem exceptional_parameters_are_algebraic (T : FiveShape) :
    ∃ tests : Finset (MvPolynomial (Fin 8) ℝ),
      (∀ p ∈ tests, p ≠ 0) ∧
      ∀ θ : Parameters, validParameters θ true → ¬ detectable T (observed T θ) →
        ∃ p ∈ tests, MvPolynomial.eval θ p = 0 := by
  sorry

theorem five_leaf_recovers_mass (T U : FiveShape) (θ η : Parameters)
    (positive : validParameters θ true) (allowed : validParameters η false)
    (good : detectable T (observed T θ)) (same : observed T θ = observed U η) :
    θ 7 = η 7 ∧ pathRetention T θ = pathRetention U η := by
  sorry

theorem five_leaf_stability (T : FiveShape) (θ : Parameters) (empirical : PairData (Fin 5))
    (ε δ β : ℝ) (positive : validParameters θ true) (errorNonnegative : 0 ≤ ε)
    (range : ∀ a b, empirical a b ∈ Set.Icc (0 : ℝ) 1)
    (symmetric : ∀ a b, empirical a b = empirical b a)
    (close : ∀ a b, a ≠ b → |empirical a b - observed T θ a b| ≤ ε)
    (gap : 16 * ε < δ) (slopeGap : 4 * ε < β)
    (falseGap : ∀ a b i j k, [a, b, i, j, k].Nodup → ¬T.Cherry a b →
      δ ≤ |rowDifference (observed T θ) a b i j k|)
    (trueGap : ∀ a b, T.Cherry a b → ∃ i j, [a, b, i, j].Nodup ∧
      β ≤ |slope (observed T θ) a b i j|)
    (a b i j k : Fin 5) (distinct : [a, b, i, j, k].Nodup)
    (minimizer : ∀ a' b' i' j' k', [a', b', i', j', k'].Nodup →
      |rowDifference empirical a b i j k| ≤ |rowDifference empirical a' b' i' j' k'|)
    (maximizer : ∀ i' j', [a, b, i', j'].Nodup →
      |slope empirical a b i' j'| ≤ |slope empirical a b i j|) :
    T.Cherry a b ∧ slope empirical a b i j ≠ 0 ∧
      |fittedMass empirical a b i j - θ 7| ≤ 8 * ε / (β - 4 * ε) := by
  sorry

theorem different_quartet_fits :
    let s := quartetWitness
    let c₁ : ℝ := 1 / 5
    let c₂ : ℝ := 10817 / 38125
    let ab := fun t => pairingLine (s 0 1) (s 2 3) t
    let ac := fun t => pairingLine (s 0 2) (s 1 3) t
    let ad := fun t => pairingLine (s 0 3) (s 1 2) t
    affineFits s c₁ ∧ affineFits s c₂ ∧ c₁ ≠ c₂ ∧
      strictTriangles s c₁ ∧ strictTriangles s c₂ ∧
      (ac c₁ = ad c₁ ∧ ad c₁ < ab c₁) ∧ (ab c₂ = ad c₂ ∧ ad c₂ < ac c₂) := by
  sorry

theorem conditional_mass_cancels (p : QuartetPattern → ℝ) (c : ℝ)
    (hc : c ∈ Set.Ico (0 : ℝ) 1) : filtered (mixedPattern p c) = filtered p := by
  sorry

theorem filtered_pair_matrix (p : QuartetPattern → ℝ) (hs : StateSymmetric p)
    (total : 0 < informativeMass p) (i j : Fin 4) (distinct : i ≠ j) :
    pairMarginal (filtered p) i j = pairMatrix uniform ((4 * splitWeight p i j - 1) / 3) ∧
    (0 < Matrix.det (pairMarginal (filtered p) i j) ↔ 1 / 4 < splitWeight p i j) := by
  sorry

theorem complementary_pair_weights (p : QuartetPattern → ℝ) (i j k l : Fin 4)
    (distinct : [i, j, k, l].Nodup) : splitWeight p i j = splitWeight p k l := by
  sorry

theorem logdet_and_parsimony_agree (v w : ℝ) (hv : 1 / 4 < v) (hw : 1 / 4 < w) :
    filteredLogDet v ≤ filteredLogDet w ↔ (2 - v) ≤ (2 - w) := by
  sorry

theorem positive_logdet_wrong_split :
    let p := jcPattern ![1 / 10, 4 / 5, 3 / 5, 2 / 5] (7 / 10)
    splitWeight p 0 1 = 12933 / 37147 ∧ splitWeight p 0 2 = 9657 / 37147 ∧
      splitWeight p 0 3 = 14557 / 37147 ∧
      (∀ j : Fin 4, j ≠ 0 → 1 / 4 < splitWeight p 0 j) ∧
      filteredLogDet (splitWeight p 0 3) < filteredLogDet (splitWeight p 0 1) ∧
      filteredLogDet (splitWeight p 0 3) < filteredLogDet (splitWeight p 0 2) := by
  sorry

end InvariantWeightChallenge
