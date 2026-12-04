import NCMQuartet.Defs

open scoped BigOperators

namespace NCMQuartetChallenge

open NCMQuartet

theorem fourier_identity (s : Split) (e : Edges) (tags : Pattern) :
    fourier (probability s e) tags = expectedFourier s e tags := by
  sorry

theorem cm_margin (rho delta : ℝ)
    (hr : 0 < rho) (hd : 0 < delta) (hd' : delta ≤ 1 / 4)
    (s t : Split) (hst : s ≠ t) (e : Edges) (he : bounded rho delta e)
    (empirical : Leaf → Leaf → ℝ)
    (h : ∀ i j, i ≠ j → |empirical i j - pairMoment s e i j| ≤ delta * rho^2 / 8) :
    cmScore empirical t < cmScore empirical s := by
  sorry

theorem ncm_margin (rho delta : ℝ) (n : ℕ)
    (hr : 0 < rho) (hd : 0 < delta) (hn : 0 < n)
    (s t : Split) (hst : s ≠ t) (edges : Fin n → Edges)
    (he : ∀ i, bounded rho delta (edges i)) :
    (n : ℝ) * delta * rho^4 ≤
      ∑ i : Fin n, (ncmScore (probability s (edges i)) s -
        ncmScore (probability s (edges i)) t) := by
  sorry

theorem cherry_balance (l h : ℝ) (hl : 0 < l) (hh : 0 < h) :
    balancedInternal l h * ((h+l)/2)^2 = h*l := by
  have hsum : h + l ≠ 0 := ne_of_gt (add_pos hh hl)
  unfold balancedInternal
  field_simp [hsum] <;> ring

theorem proper_marginals_agree (s t : Split) (l h : ℝ)
    (hl : 0 < l) (hh : 0 < h) (hlh : l ≤ h) (hh1 : h < 1)
    (subset : Finset Leaf) (hsub : subset.card < 4) (x : Pattern) :
    properMarginal (mixedLaw s l h) subset x = properMarginal (mixedLaw t l h) subset x := by
  sorry

theorem cm_squared_distance (s t : Split) (hst : s ≠ t) (rho delta : ℝ) :
    sqDistance (cmLaw s rho delta) (cmLaw t rho delta) =
      (12/256 : ℝ) * delta^2 * (rho^4 + rho^8) := by
  sorry

theorem ncm_squared_distance (s t : Split) (hst : s ≠ t) (l h : ℝ)
    (hl : 0 < l) (hh : 0 < h) (hlh : l ≤ h) (hh1 : h < 1) :
    sqDistance (mixedLaw s l h) (mixedLaw t l h) =
      (12/256 : ℝ) * (1 - balancedInternal l h)^2 * (l*h)^4 := by
  sorry

theorem sample_length_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (rho delta epsilon : ℝ) (n : ℕ),
        0 < rho → rho ≤ 1 / 8 → 0 < delta → delta ≤ 1 / 4 →
        0 < epsilon → epsilon ≤ 1 / 4 →
        (CanRecover .cm n rho delta epsilon → c * rate 4 rho delta epsilon ≤ n) ∧
        (C * rate 4 rho delta epsilon ≤ n → CanRecover .cm n rho delta epsilon) ∧
        (CanRecover .ncm n rho delta epsilon → c * rate 8 rho delta epsilon ≤ n) ∧
        (C * rate 8 rho delta epsilon ≤ n → CanRecover .ncm n rho delta epsilon) := by
  sorry

end NCMQuartetChallenge
