module

public import StructuralRegimes.Main

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Filter Topology


namespace StructuralRegimesChallenge

open StructuralRegimes

variable {c a : ℕ}

/-- Equation (1), equilibrium length normalization. -/
theorem length_mass (m : Model c a) (n : ℕ) :
    (∑ x ∈ wordsAtLength c a n, wordMass m x) = m.lengthLaw n := by
  exact StructuralRegimesResults.length_mass m n

/-- Equations (1)–(2), insertion and reverse deletion balance. -/
theorem birth_balance (m : Model c a) (x : Word c a) (j : ℕ)
    (hj : j ≤ x.length) (u : Mark c a) :
    wordMass m x * birth m x j u = wordMass m (insert x j u) * m.death u.1 := by
  exact StructuralRegimesResults.birth_balance m x j hj u

/-- Equation (3), local category resampling balance. -/
theorem switch_balance (m : Model c a) (x : Word c a) (j : ℕ)
    (u : Mark c a) (hu : x[j]? = some u) (k : Fin c) :
    let y := insert (remove x j) j (k, u.2)
    wordMass m x * m.switch * switchProb m x j k u.2 =
      wordMass m y * m.switch * switchProb m y j u.1 u.2 := by
  exact StructuralRegimesResults.switch_balance m x j u hu k

/-- Equation (3), local category law normalization. -/
theorem switch_normalized (m : Model c a) (x : Word c a) (j : ℕ) (r : Fin a) :
    positiveDistribution (fun k => switchProb m x j k r) := by
  exact StructuralRegimesResults.switch_normalized m x j r

/-- Theorem 1, single-site substitution balance. -/
theorem substitution_balance (m : Model c a) (x : Word c a) (j : ℕ)
    (u : Mark c a) (hu : x[j]? = some u) (b : Fin a) :
    let y := insert (remove x j) j (u.1,b)
    wordMass m x * m.substitution u.1 u.2 b =
      wordMass m y * m.substitution u.1 b u.2 := by
  exact StructuralRegimesResults.substitution_balance m x j u hu b

/-- Theorem 1, geometric one-category birth rate. -/
theorem tkf_birth {a : ℕ} (m : Model 1 a) (rho : ℝ)
    (hrho : 0 < rho ∧ rho < 1)
    (hgeom : ∀ n, m.lengthLaw n = (1 - rho) * rho ^ n)
    (x : Word 1 a) (j : ℕ) (_hj : j ≤ x.length) (u : Mark 1 a) :
    birth m x j u = rho * m.death u.1 * m.emission u.1 u.2 := by
  exact StructuralRegimesResults.tkf_birth m rho hrho hgeom x j _hj u

/-- Section 2, exact birth-rate contrast between homogeneous interiors. -/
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
  exact StructuralRegimesResults.regional_birth_contrast m p hp h00 h11 h01 h10 x y j hj hlen hxl hxr hyl hyr

/-- Theorem 2, marked stationary reverse deletion flow across the cutoff. -/
theorem reverse_crossing_flux (m : Model c a) (M : ℕ) :
    (∑ x ∈ wordsAtLength c a (M+1), wordMass m x *
      (x.map (fun u => m.death u.1)).sum) = flux m M := by
  exact StructuralRegimesResults.reverse_crossing_flux m M

/-- Theorem 2, convergence of the root tail and flux bound. -/
theorem error_vanishes {V : Type} [Fintype V] (m : Model c a) (tree : Phylogeny V) :
    Tendsto (bound m tree) atTop (𝓝 0) := by
  exact StructuralRegimesResults.error_vanishes m tree

end StructuralRegimesChallenge
