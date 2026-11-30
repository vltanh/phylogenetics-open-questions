import RadiusNonuniqueness.Defs

set_option autoImplicit false

open scoped BigOperators

namespace RadiusNonuniqueness

/-- The real-parameter theorem behind the finite certificate.
The coordinate array and all edge weights are unrestricted real numbers. -/
theorem finite_cone_gap
    {P S : Type*} [Fintype P] [DecidableEq S]
    (edges : Finset S) (a : P → ℝ) (b : S → P → ℝ)
    (w : S → ℝ) (d : P → ℝ) (m ε : ℝ)
    (hm : 0 < m) (heps : ε < m / 2)
    (hw : ∀ s ∈ edges, m ≤ w s)
    (herr : ∀ p, |d p - ∑ s ∈ edges, w s * b s p| ≤ ε)
    (hgap : ∀ s ∈ edges, 0 ≤ ∑ p : P, a p * b s p)
    (hnorm : 0 < ∑ p : P, |a p|)
    (hcertificate : (∑ p : P, |a p|) ≤
      2 * ∑ s ∈ edges, ∑ p : P, a p * b s p) :
    0 < ∑ p : P, a p * d p := by
  have hsignal :
      (∑ p : P, a p * (∑ s ∈ edges, w s * b s p)) =
        ∑ s ∈ edges, w s * (∑ p : P, a p * b s p) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s hs
    apply Finset.sum_congr rfl
    intro p hp
    ring
  have hdecomp :
      (∑ p : P, a p * d p) =
        (∑ s ∈ edges, w s * (∑ p : P, a p * b s p)) +
        (∑ p : P, a p * (d p - ∑ s ∈ edges, w s * b s p)) := by
    rw [← hsignal]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hedge :
      m * (∑ s ∈ edges, ∑ p : P, a p * b s p) ≤
        ∑ s ∈ edges, w s * (∑ p : P, a p * b s p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s hs
    exact mul_le_mul_of_nonneg_right (hw s hs) (hgap s hs)
  have hone (p : P) :
      -ε * |a p| ≤ a p * (d p - ∑ s ∈ edges, w s * b s p) := by
    have habs :
        |a p * (d p - ∑ s ∈ edges, w s * b s p)| ≤ |a p| * ε := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (herr p) (abs_nonneg _)
    have hlower := neg_abs_le (a p * (d p - ∑ s ∈ edges, w s * b s p))
    nlinarith
  have hnoise :
      -ε * (∑ p : P, |a p|) ≤
        ∑ p : P, a p * (d p - ∑ s ∈ edges, w s * b s p) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => hone p
  have hcertscaled :
      (m / 2) * (∑ p : P, |a p|) ≤
        m * (∑ s ∈ edges, ∑ p : P, a p * b s p) := by
    have hscaled := mul_le_mul_of_nonneg_left hcertificate (le_of_lt hm)
    nlinarith
  have hpositive : 0 < (m / 2 - ε) * (∑ p : P, |a p|) :=
    mul_pos (sub_pos.mpr heps) hnorm
  nlinarith

theorem certified_has_half_radius (a : Coefficients) (hc : Certified a) :
    HasRadius a (1 / 2) := by
  intro t w m ε d hm hw heps hsmall herr u hne
  obtain ⟨hg, hn, hs⟩ := hc t u (Ne.symm hne)
  have hgR : ∀ s ∈ splits (topology t),
      0 ≤ ∑ p : Coord, ((a u p - a t p : ℤ) : ℝ) * (cut s p : ℝ) := by
    intro s hmem
    have h := hg s hmem
    unfold gap at h
    exact_mod_cast h
  have hnR : 0 < ∑ p : Coord, |((a u p - a t p : ℤ) : ℝ)| := by
    unfold normDifference at hn
    exact_mod_cast hn
  have hsR :
      (∑ p : Coord, |((a u p - a t p : ℤ) : ℝ)|) ≤
        2 * ∑ s ∈ splits (topology t),
          ∑ p : Coord, ((a u p - a t p : ℤ) : ℝ) * (cut s p : ℝ) := by
    unfold normDifference signal gap at hs
    exact_mod_cast hs
  have hsmall' : ε < m / 2 := by nlinarith
  have hpositive := finite_cone_gap
    (splits (topology t))
    (fun p : Coord => ((a u p - a t p : ℤ) : ℝ))
    (fun s p => (cut s p : ℝ))
    w d m ε hm hsmall' hw herr hgR hnR hsR
  simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib] at hpositive
  unfold score
  exact div_lt_div_of_pos_right (by linarith) (by norm_num)

theorem score_of_integer_data (a : Coefficients) (t : TreeId) (d : Coord → ℤ) :
    score a t (fun p => (d p : ℝ)) = (integerScore a t d : ℝ) / 32 := by
  simp [score, integerScore]

theorem score_of_half_integer_data (a : Coefficients) (t : TreeId) (d : Coord → ℤ) :
    score a t (fun p => (d p : ℝ) / 2) = (integerScore a t d : ℝ) / 64 := by
  simp only [score, integerScore, Int.cast_sum, Int.cast_mul]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  ring

theorem treeMetric_unit (t : TreeId) (p : Coord) :
    treeMetric t (fun _ => 1) p = (unitMetric t p : ℝ) := by
  simp [treeMetric, unitMetric]

/-- A positive weighted sum preserves a strict preference witnessed by one
active observation, if every observation weakly prefers the target. -/
theorem mixture_strict_preference
    {I A O : Type*} [Fintype I]
    (weights : I → ℝ) (observe : I → A → O) (cost : I → O → ℝ)
    (a b : A)
    (hweights : ∀ i, 0 ≤ weights i)
    (hweak : ∀ i, cost i (observe i a) ≤ cost i (observe i b))
    (hstrict : ∀ i, observe i a ≠ observe i b →
      cost i (observe i a) < cost i (observe i b))
    (hwitness : ∃ i, 0 < weights i ∧ observe i a ≠ observe i b) :
    WeightedScore weights observe cost a < WeightedScore weights observe cost b := by
  obtain ⟨i, hi, hobs⟩ := hwitness
  unfold WeightedScore
  apply Finset.sum_lt_sum
  · intro j hj
    exact mul_le_mul_of_nonneg_left (hweak j) (hweights j)
  · exact ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left (hstrict i hobs) hi⟩

/-- The unrestricted sufficiency statement: all candidates are separated by
the positive-weight restriction maps. -/
theorem separating_mixture_unique
    {I A O : Type*} [Fintype I]
    (weights : I → ℝ) (observe : I → A → O)
    (hweights : ∀ i, 0 ≤ weights i)
    (hseparate : ActiveSeparating weights observe)
    (target : A) (cost : I → O → ℝ)
    (hweak : ∀ (i : I) (other : A),
      cost i (observe i target) ≤ cost i (observe i other))
    (hstrict : ∀ (i : I) (other : A), observe i target ≠ observe i other →
      cost i (observe i target) < cost i (observe i other)) :
    ∀ other : A, other ≠ target →
      WeightedScore weights observe cost target <
        WeightedScore weights observe cost other := by
  intro other hne
  exact mixture_strict_preference weights observe cost target other
    hweights (fun i => hweak i other) (fun i => hstrict i other)
    (hseparate target other (Ne.symm hne))

/-- Necessity has no statistical hypothesis: without separation two candidates
have exactly the same score for every possible observation-cost array. -/
theorem nonseparating_identical_scores
    {I A O : Type*} [Fintype I]
    (weights : I → ℝ) (observe : I → A → O)
    (hweights : ∀ i, 0 ≤ weights i)
    (hseparate : ¬ActiveSeparating weights observe) :
    ∃ a b : A, a ≠ b ∧
      ∀ cost : I → O → ℝ,
        WeightedScore weights observe cost a = WeightedScore weights observe cost b := by
  classical
  unfold ActiveSeparating at hseparate
  push_neg at hseparate
  obtain ⟨a, b, hab, hequal⟩ := hseparate
  refine ⟨a, b, hab, ?_⟩
  intro cost
  unfold WeightedScore
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hpos : 0 < weights i
  · rw [hequal i hpos]
  · have hzero : weights i = 0 := le_antisymm (le_of_not_gt hpos) (hweights i)
    simp [hzero]

end RadiusNonuniqueness
