module

public import StructuralRegimes.Defs

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Filter Topology

namespace StructuralRegimesChallenge

open StructuralRegimes

variable {c a : ℕ}

/-- Equation (1): the word mass at each length is the given length probability. -/
theorem length_mass (m : Model c a) (n : ℕ) :
    (∑ x ∈ wordsAtLength c a n, wordMass m x) = m.lengthLaw n := by
  sorry

/-- Equations (1)--(2): balance for a specific insertion and its reverse deletion. -/
theorem birth_balance (m : Model c a) (x : Word c a) (j : ℕ)
    (hj : j ≤ x.length) (u : Mark c a) :
    wordMass m x * birth m x j u = wordMass m (insert x j u) * m.death u.1 := by
  sorry

/-- Equation (3): category changes balance while the residue is fixed. -/
theorem switch_balance (m : Model c a) (x : Word c a) (j : ℕ)
    (u : Mark c a) (hu : x[j]? = some u) (k : Fin c) :
    let y := insert (remove x j) j (k, u.2)
    wordMass m x * m.switch * switchProb m x j k u.2 =
      wordMass m y * m.switch * switchProb m y j u.1 u.2 := by
  sorry

/-- Theorem 1: summing over event labels preserves detailed balance. -/
theorem generator_balance (m : Model c a) (x y : Word c a) :
    wordMass m x * generator m x y = wordMass m y * generator m y x := by
  sorry

/-- Theorem 1: a uniform linear envelope on holding rates. -/
theorem linear_departure (m : Model c a) :
    ∃ D : ℝ, 0 < D ∧ ∀ x, departure m x ≤ D * (x.length + 1) := by
  sorry

/-- Theorem 1: unrestricted transitions are conservative and reversible. -/
theorem full_kernel (m : Model c a) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∀ x y, 0 ≤ kernel m t x y) ∧
    (∀ x, HasSum (kernel m t x) 1) ∧
    (∀ x y, wordMass m x * kernel m t x y = wordMass m y * kernel m t y x) ∧
    (∀ x y, kernel m (s + t) x y = ∑' z, kernel m s x z * kernel m t z y) := by
  sorry

/-- Theorem 1: the geometric one-category specialization has TKF91 gap birth rates. -/
theorem tkf_birth {a : ℕ} (m : Model 1 a) (rho : ℝ)
    (hrho : 0 < rho ∧ rho < 1)
    (hgeom : ∀ n, m.lengthLaw n = (1 - rho) * rho ^ n)
    (x : Word 1 a) (j : ℕ) (hj : j ≤ x.length) (u : Mark 1 a) :
    birth m x j u = rho * m.death u.1 * m.emission u.1 u.2 := by
  sorry

/-- Theorem 2: the upward stationary flux equals the mean stationary reverse death rate. -/
theorem crossing_flux (m : Model c a) (M : ℕ) :
    (∑ x ∈ wordsAtLength c a M, wordMass m x *
      ∑ y ∈ wordsAtLength c a (M + 1), generator m x y) = flux m M := by
  sorry

/-- Theorem 2: the finite killed likelihood is a lower bound with the flux error bound. -/
theorem likelihood_interval {V : Type} [Fintype V] (m : Model c a)
    (tree : Phylogeny V) (obs : V → List (Fin a)) (M : ℕ) :
    0 ≤ likelihood m tree obs - killedLikelihood m tree obs M ∧
    likelihood m tree obs - killedLikelihood m tree obs M ≤ bound m tree M := by
  sorry

/-- Theorem 2: the error bound converges to zero for a length law with finite mean. -/
theorem error_vanishes {V : Type} [Fintype V] (m : Model c a) (tree : Phylogeny V) :
    Tendsto (bound m tree) atTop (𝓝 0) := by
  sorry


/-- Section 2 example: the exact regional birth contrast for two homogeneous interiors. -/
theorem regional_birth_contrast {a : ℕ} (m : Model 2 a) (p : ℝ)
    (hp : 1 / 2 < p ∧ p < 1)
    (h00 : m.next 0 0 = p) (h11 : m.next 1 1 = p)
    (h01 : m.next 0 1 = 1 - p) (h10 : m.next 1 0 = 1 - p)
    (x y : Word 2 a) (j : ℕ) (hj : 0 < j) (hlen : x.length = y.length)
    (hxl : (x[j - 1]?).map Prod.fst = some 0) (hxr : (x[j]?).map Prod.fst = some 0)
    (hyl : (y[j - 1]?).map Prod.fst = some 1) (hyr : (y[j]?).map Prod.fst = some 1) :
    (∑ u : Mark 2 a, birth m x j u) - (∑ u : Mark 2 a, birth m y j u) =
      (m.lengthLaw (x.length + 1) / m.lengthLaw x.length) *
        (m.death 0 - m.death 1) * (2 * p - 1) / p := by
  sorry

/-- Theorem 2: finite pruning computes the killed likelihood. -/
theorem pruning_eq_killed {V : Type} [Fintype V] (m : Model c a)
    (tree : Phylogeny V) (obs : V → List (Fin a)) (M : ℕ) :
    prunedLikelihood m tree obs M = killedLikelihood m tree obs M := by
  sorry

end StructuralRegimesChallenge
