import CfnFullSupport.Defs

open scoped BigOperators

namespace CfnFullSupportChallenge

theorem spectrum_recovers_even_moment (split : Split) (v : Fidelity) (tips : Finset Taxon)
    (hEven : tips.card % 2 = 0) :
    moment (foldedSpectrum split v) tips = modelMoment split v tips := by
  sorry

theorem explicit_counts_are_a_tilt :
    positiveLaw centerData ∧ positiveLaw centerFit ∧
      ∀ site, centerData site = centerFit site * (1 - (1/8 : ℝ) * crossSum site) := by
  sorry

theorem supporting_likelihood_gap {X : Type} [Fintype X] (data q0 q h : X → ℝ) (eps rho : ℝ)
    (h0 : positiveLaw q0) (hQ : positiveLaw q) (hData : positiveLaw data)
    (hEq : ∀ x, data x = q0 x * (1 - eps * h x))
    (hCentered : (∑ x, q0 x * h x) = 0) (hLower : ∀ x, rho ≤ data x) :
    eps * (∑ x, q x * h x) + (rho / 2) * (∑ x, (q x - q0 x) ^ 2) ≤
      likelihoodLog data q0 - likelihoodLog data q := by
  sorry

theorem explicit_four_taxon_maxima (split : Split) (v : Fidelity) :
    isMaximum allInCube centerData split v ↔
      split = .ab_cd ∧ allInCube v ∧ v.internal = 0 ∧ hasPendantProducts v (1/2) (1/2) := by
  sorry

theorem stable_four_taxon_maxima (data : QuartetLaw) (hData : positiveLaw data)
    (hNear : dataDistance data centerData ≤ 1 / (2 : ℝ)^40) (split : Split) (v : Fidelity) :
    isMaximum allInCube data split v ↔
      split = .ab_cd ∧ allInCube v ∧ v.internal = 0 ∧
        hasPendantProducts v (moment data {0, 1}) (moment data {2, 3}) := by
  sorry

theorem no_finite_maximum_in_neighborhood (data : QuartetLaw) (hData : positiveLaw data)
    (hNear : dataDistance data centerData ≤ 1 / (2 : ℝ)^40) :
    ¬ ∃ split v, isMaximum allFinite data split v := by
  sorry

theorem fixed_topology_finite_spectrum_injective (split : Split) (v w : Fidelity)
    (hV : allFinite v) (hW : allFinite w) (hEq : foldedSpectrum split v = foldedSpectrum split w) :
    v.pendant = w.pendant ∧ v.internal = w.internal := by
  sorry

theorem regular_data_directions {patterns edges : ℕ}
    (rows : Fin edges → Fin patterns → ℝ) (q : Fin patterns → ℝ)
    (hIndependent : LinearIndependent ℝ rows) (hProb : positiveLaw q)
    (hCentered : ∀ i, (∑ site, rows i site * q site) = 0)
    (target : Fin edges → ℝ) :
    ∃ perturbation : Fin patterns → ℝ, (∑ site, perturbation site) = 0 ∧
      ∀ i, (∑ site, rows i site * perturbation site) = target i := by
  sorry

theorem positive_counts_exclude_polynomial_likelihood_ridge {patterns : ℕ}
    (p : Fin patterns → Polynomial ℝ) (counts : Fin patterns → ℕ)
    (hPos : ∀ i, 0 < counts i) (value : ℝ) (hNonzero : value ≠ 0)
    (hProduct : (∏ i, p i ^ counts i) = Polynomial.C value) :
    ∀ i, (p i).natDegree = 0 := by
  sorry

end CfnFullSupportChallenge
