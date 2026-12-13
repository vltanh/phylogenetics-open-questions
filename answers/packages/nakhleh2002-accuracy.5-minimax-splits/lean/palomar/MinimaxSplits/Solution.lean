import MinimaxSplits.Defs

noncomputable section

open scoped BigOperators
open MinimaxSplits

namespace MinimaxSplitsChallenge

/-- Theorem 1, finite no-data weights on rooted shapes after removing an outgroup. -/
theorem path_dp_exact (n : ℕ) (hn : 4 ≤ n) :
    (∀ t : Shape, t.leaves = n - 1 → t.pathValue n ≤ splitDP n) ∧
    ∃ t : Shape, t.leaves = n - 1 ∧ t.pathValue n = splitDP n := by
  sorry

/-- Theorem 1, a maximizing shape has at least C - 1 cherries.
    hp bounds the contributions of all its other splits. -/
theorem almost_max_cherries (n c : ℕ) (hn : 6 ≤ n) (hc : c ≤ n / 2)
    (hp : (↑(n / 2) : ℚ) * pathWeight n 2 ≤
      (c : ℚ) * pathWeight n 2 + (↑(n - 3 - c) : ℚ) * pathWeight n 3) :
    n / 2 ≤ c + 1 := by
  sorry

/-- Theorem 1, for n ≥ 8 the noncherry contributions against a path prior
    cannot make it yield more overlap than a true tree with three cherries. -/
theorem caterpillar_least_favorable (n c : ℕ) (hn : 8 ≤ n)
    (hc : n / 2 ≤ c + 1) (hc' : c ≤ n / 2) :
    (c : ℚ) * pathWeight n 2 + (↑(n - 3 - c) : ℚ) * pathWeight n 3 ≤
      (3 / 2 : ℚ) * (c : ℚ) * pathWeight n 2 := by
  sorry

/-- Theorem 1, bounded recall transfers from the common limiting star.
    The total-variation convergence is a manuscript bridge. -/
theorem bounded_payoff_transfer {X : Type*} (xs : Finset X)
    (p q stat : X → ℝ) (hstat : ∀ x ∈ xs, 0 ≤ stat x ∧ stat x ≤ 1)
    (hnorm : ∑ x ∈ xs, p x = ∑ x ∈ xs, q x) :
    |accumulate xs p stat - accumulate xs q stat| ≤
      (∑ x ∈ xs, |p x - q x|) / 2 := by
  sorry

/-- Theorem 2, Equation (8), the only correlation correction in the conditional law. -/
theorem cherry_covariance {q : ℕ} (hq : 0 < q) (theta phi : ℝ)
    (z x y v : Fin q) :
    cherryLaw theta phi z x y v - productLaw theta phi z x y v =
      transition (theta * phi) z v * theta ^ 2 *
        (transition phi z x * (if x = y then 1 else 0) -
          transition phi z x * transition phi z y) := by
  sorry

/-- Theorem 2, exact L1 deviation from the product of leaf marginals. -/
theorem conditioned_l1 {q : ℕ} (hq : 2 ≤ q) (theta phi : ℝ)
    (htheta : theta ∈ Set.Icc (0 : ℝ) 1) (hphi : phi ∈ Set.Icc (0 : ℝ) 1)
    (z : Fin q) :
    (∑ x : Fin q, ∑ y : Fin q, ∑ v : Fin q,
       |cherryLaw theta phi z x y v - productLaw theta phi z x y v|) =
      2 * a q * signal theta phi := by
  sorry

/-- Theorem 2, a common positive atom bound at the tips. -/
theorem conditioned_atom_bound {q : ℕ} (hq : 2 ≤ q) (theta phi theta0 : ℝ)
    (htheta : 0 ≤ theta) (hθ : theta ≤ theta0) (hθ0 : theta0 < 1)
    (hphi : phi ∈ Set.Icc (0 : ℝ) 1) (z x y v : Fin q) :
    ((1 - theta0) / (q : ℝ)) ^ 3 ≤ cherryLaw theta phi z x y v := by
  sorry

/-- Theorem 2, exact difference in mismatch probability for the two pairs. -/
theorem pair_mismatch_gap {q : ℕ} (hq : 2 ≤ q) (theta phi : ℝ) (z : Fin q) :
    (∑ x : Fin q, ∑ y : Fin q, ∑ v : Fin q,
       cherryLaw theta phi z x y v *
         ((if x = v then 0 else 1) - (if x = y then 0 else 1))) =
      a q * signal theta phi := by
  sorry

/-- Theorem 2, the binomial comparison used after the product-posterior step. -/
theorem increasing_binomial_tail (n k : ℕ) (p q : ℝ)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    coinTail n k p ≤ coinTail n k q := by
  sorry

/-- Theorem 3, the deterministic log-correction part of the uniform upper bound. -/
theorem corrected_distance_error (lam rho exact observed : ℝ)
    (hlam : 0 < lam) (hrho : 0 < rho)
    (hexact : rho / 2 ≤ exact) (hobs : rho / 2 ≤ observed) :
    |(-Real.log observed / lam) - (-Real.log exact / lam)| ≤
      (2 / (lam * rho)) * |observed - exact| := by
  sorry

end MinimaxSplitsChallenge
