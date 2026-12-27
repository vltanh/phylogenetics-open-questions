import QuartetVariance.Defs

open scoped BigOperators

namespace QuartetVarianceChallenge

open QuartetVariance

/-- Lemma 1, all quartet differences give the stated multiple of the projected norm. -/
theorem quartet_loss_identity {r : ℕ} (hr : 4 ≤ r) (d : Table r) (sym : Symmetric d) :
    sumQuartetContrasts d = ((r : ℝ)-1)*((r : ℝ)-2)*projectedSquare d := by
  sorry

/-- Theorem 2, loss difference from the closed first-step weight. -/
theorem first_weight_optimal {q m N : ℕ} (hq : 3 ≤ q) (hm : 2 ≤ m) (hmq : m ≤ q)
    (v : Vec N) (x y : Fin N → Bool) (outside : Fin N → Fin q → Bool)
    (hcard : ∀ r, indicator (x r) + indicator (y r) +
      (∑ i : Fin q, indicator (outside r i)) = (m : ℝ))
    (hpos : ∀ r, 0 ≤ v r)
    (htotal : 0 < exclusive v x y + exclusive v y x) :
    let opt := firstOptimum (q := q) (m := m) v x y
    0 ≤ opt ∧ opt ≤ 1 ∧
      ∀ weight : ℝ, firstLoss v x y outside weight - firstLoss v x y outside opt =
        cliqueStarScale q m * (exclusive v x y + exclusive v y x) * (weight-opt)^2 := by
  sorry

/-- Theorem 3, pass the common-weight update through the covariance factors. -/
theorem covariance_reduction {N : ℕ} (v a b c d e : Vec N) (weight : ℝ) :
    entryCovariance v (weight • a + (1-weight) • b) c d e =
      weight * entryCovariance v a c d e + (1-weight) * entryCovariance v b c d e := by
  sorry

/-- Theorem 3, compute the projected product-table norm from vertex moments. -/
theorem product_projection {r : ℕ} (hr : 4 ≤ r) (z : Vec r) :
    let t := ∑ i : Fin r, z i
    let s := ∑ i : Fin r, (z i)^2
    let d := fun i : Fin r => z i * (t-z i)
    projectedSquare (productTable z) =
      (s^2-(∑ i : Fin r, (z i)^4))/2
      - (∑ i : Fin r, (d i)^2)/((r : ℝ)-2)
      + (∑ i : Fin r, d i)^2/(2*((r : ℝ)-1)*((r : ℝ)-2)) := by
  sorry

/-- Theorem 4, the remaining split probability decreases with symmetric Gaussian noise. -/
theorem gaussian_split_probability (g v w : ℝ) (hg : 0 < g) (hv : 0 ≤ v) (hvw : v < w) :
    winProbability g w < winProbability g v := by
  sorry

/-- Shared edge noise: the transformed cut is a scaled split plus pendant terms. -/
theorem shared_edge_decomposition (total cA cB : ℝ) (a b : Bool) :
    splitCoefficient total cA cB a b =
      pendantCoefficient total cA cB a + pendantCoefficient total cA cB b
        + (if a = b then 0 else (cA+cB)/2) := by
  sorry

end QuartetVarianceChallenge
