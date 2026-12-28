module

public import FiniteRateStar.Results

public section

namespace FiniteRateStarChallenge

open FiniteRateStar
open scoped BigOperators

/-- Theorem 1. All positive pendant lengths and finite rate laws on the star. -/
theorem arbitrary_star {n m m' K : ℕ} (hn : 4 * K + 2 ≤ n)
    (g g' : Generator) (hg : g.valid) (hg' : g'.valid)
    (w : RateLaw m) (w' : RateLaw m') (hw : w.valid K) (hw' : w'.valid K)
    (t t' : Fin n → ℝ) (ht : ∀ i, 0 < t i) (ht' : ∀ i, 0 < t' i)
    (heq : starLaw g w t = starLaw g' w' t') :
    g = g' ∧ t = t' ∧ w.mass = w'.mass := by
  exact FiniteRateStar.arbitrary_star hn g g' hg hg' w w' hw hw' t t' ht ht' heq

/-- Theorem 2. A uniform star is recovered even among arbitrary tree competitors. -/
theorem uniform_star {n v m m' K : ℕ} (hn : 4 * K ≤ n)
    (g g' : Generator) (hg : g.valid) (hg' : g'.valid)
    (w : RateLaw m) (w' : RateLaw m') (hw : w.valid K) (hw' : w'.valid K)
    (d : ℝ) (hd : 0 < d) (t' : Tree n v) (ht' : t'.valid)
    (heq : starLaw g w (fun _ : Fin n => d) = treeLaw g' w' t') :
    g = g' ∧ t'.equalStar d ∧ w.mass = w'.mass := by
  exact FiniteRateStar.uniform_star hn g g' hg hg' w w' hw hw' d hd t' ht' heq

/-- Theorem 3, upper bound. One skew mode supplies all the required moments. -/
theorem equal_input_upper {n v m m' K : ℕ} (hn : 2 * K + 1 ≤ n)
    (g g' : Generator) (hg : g.valid) (hg' : g'.valid) (hei : g.equalInput)
    (w : RateLaw m) (w' : RateLaw m') (hw : w.valid K) (hw' : w'.valid K)
    (d : ℝ) (hd : 0 < d) (t' : Tree n v) (ht' : t'.valid)
    (heq : starLaw g w (fun _ : Fin n => d) = treeLaw g' w' t') :
    g = g' ∧ t'.equalStar d ∧ w.mass = w'.mass := by
  exact FiniteRateStar.equal_input_upper hn g g' hg hg' hei w w' hw hw' d hd t' ht' heq

/-- Theorem 3, lower bound. The alternating generalized Vandermonde kernel gives a collision. -/
theorem equal_input_lower (K : ℕ) (hK : 1 ≤ K)
    (g : Generator) (hg : g.valid) (hei : g.equalInput) :
    ∃ (w : RateLaw (K + 1)) (w' : RateLaw K) (d d' : ℝ),
      w.valid K ∧ w'.valid K ∧ 0 < d ∧ 0 < d' ∧
      w.mass ≠ w'.mass ∧
      starLaw g w (fun _ : Fin (2 * K) => d) =
        starLaw g w' (fun _ : Fin (2 * K) => d') := by
  exact FiniteRateStar.equal_input_lower K hK g hg hei

/-- The first conditional-mean gamma bin is strictly increasing with shape. -/
theorem gamma_first_bin_strict (α β q q' u : ℝ) (hα : 0 < α) (h : α < β)
    (hq : 0 < q) (hq' : 0 < q') (hu : 0 < u ∧ u < 1)
    (ha : gammaFirstMass α q = u) (hb : gammaFirstMass β q' = u) :
    gammaFirstMoment α q < gammaFirstMoment β q' := by
  exact FiniteRateStar.gamma_first_bin_strict α β q q' u hα h hq hq' hu ha hb

end FiniteRateStarChallenge
