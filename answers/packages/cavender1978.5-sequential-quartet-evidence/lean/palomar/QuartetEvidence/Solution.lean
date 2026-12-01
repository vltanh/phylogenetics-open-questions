import QuartetEvidence.Optimality

set_option autoImplicit false

namespace QuartetEvidenceChallenge
open QuartetEvidence

theorem raw_eq_fourier (a b c d t : ℝ) (x : Pattern) :
    rawPatternMass a b c d t x = fourierMass (spectrum12 a b c d t) x := by
  exact QuartetEvidence.raw_eq_fourier a b c d t x

theorem raw13_eq_fourier (a b c d t : ℝ) (x : Pattern) :
    rawPatternMass a c b d t (x.2.1, x.1, x.2.2) =
      fourierMass (spectrum13 a b c d t) x := by
  exact QuartetEvidence.raw13_eq_fourier a b c d t x

theorem raw14_eq_fourier (a b c d t : ℝ) (x : Pattern) :
    rawPatternMass a d b c t (x.2.2, x.1, x.2.1) =
      fourierMass (spectrum14 a b c d t) x := by
  exact QuartetEvidence.raw14_eq_fourier a b c d t x

theorem contrast_ternary (x y : Pattern) :
    contrast x y = -1 ∨ contrast x y = 0 ∨ contrast x y = 1 := by
  exact QuartetEvidence.contrast_ternary x y

theorem observed_plus (q : Spectrum) :
    observedProb q .plus =
      (1 + q.q1234^2 - q.q14^2 - q.q23^2 +
        2 * (q.q12 * q.q34 - q.q13 * q.q24)) / 8 := by
  exact QuartetEvidence.observed_plus q

theorem observed_minus (q : Spectrum) :
    observedProb q .minus =
      (1 + q.q1234^2 - q.q14^2 - q.q23^2 -
        2 * (q.q12 * q.q34 - q.q13 * q.q24)) / 8 := by
  exact QuartetEvidence.observed_minus q

theorem observed_zero (q : Spectrum) :
    observedProb q .zero =
      1 - (1 + q.q1234^2 - q.q14^2 - q.q23^2) / 4 := by
  exact QuartetEvidence.observed_zero q

theorem observed_correct_split (a b c d t : ℝ) :
    observedLaw (spectrum12 a b c d t) = alternativeLaw (a*d) (b*c) (t^2) := by
  exact QuartetEvidence.observed_correct_split a b c d t

theorem observed_wrong_split (a b c d t : ℝ) :
    observedLaw (spectrum13 a b c d t) = nullLaw (a*d) (b*c) (t^2) := by
  exact QuartetEvidence.observed_wrong_split a b c d t

theorem observed_third_split (a b c d t : ℝ) :
    observedLaw (spectrum14 a b c d t) = nullLaw (a*d) (b*c) 1 := by
  exact QuartetEvidence.observed_third_split a b c d t

theorem signal_formula (a b c d t : ℝ) :
    (observedLaw (spectrum12 a b c d t)).plus -
      (observedLaw (spectrum12 a b c d t)).minus = a*b*c*d*(1-t^2)/2 := by
  exact QuartetEvidence.signal_formula a b c d t

theorem activity_formula (a b c d t : ℝ) :
    (observedLaw (spectrum12 a b c d t)).plus +
      (observedLaw (spectrum12 a b c d t)).minus =
        (1 + (a*b*c*d)^2 - (a*d*t)^2 - (b*c*t)^2)/4 := by
  exact QuartetEvidence.activity_formula a b c d t

theorem null_law_in_triangle {s t u : ℝ}
    (hs : InUnit s) (ht : InUnit t) (hu : InUnit u) : Null (nullLaw s t u) := by
  exact QuartetEvidence.null_law_in_triangle hs ht hu

theorem null_vertices :
    nullLaw 1 1 1 = vertexZero ∧
    nullLaw 0 0 0 = vertexBalanced ∧
    nullLaw 1 1 0 = vertexNegative := by
  exact QuartetEvidence.null_vertices

theorem null_convex_coefficients (p : Triple) (hp : Null p) :
    0 ≤ 1-6*p.plus-2*p.minus ∧ 0 ≤ 8*p.plus ∧
    0 ≤ 2*(p.minus-p.plus) ∧
    (1-6*p.plus-2*p.minus) + 8*p.plus + 2*(p.minus-p.plus) = 1 ∧
    ∀ e : Triple, expectation p e =
      (1-6*p.plus-2*p.minus) * expectation vertexZero e +
      (8*p.plus) * expectation vertexBalanced e +
      (2*(p.minus-p.plus)) * expectation vertexNegative e := by
  exact QuartetEvidence.null_convex_coefficients p hp

theorem admissible_iff_universal (e : Triple) : Admissible e ↔ Universal e := by
  exact QuartetEvidence.admissible_iff_universal e

theorem actual_family_iff (e : Triple) :
    (Nonnegative e ∧ ∀ s t u : ℝ, InUnit s → InUnit t → InUnit u →
      expectation (nullLaw s t u) e ≤ 1) ↔ Admissible e := by
  exact QuartetEvidence.actual_family_iff e

theorem closed_frontier (e : Triple) (he : Admissible e) :
    Admissible ⟨8-e.minus-6*e.zero, e.minus, e.zero⟩ ∧
    e.plus ≤ 8-e.minus-6*e.zero := by
  exact QuartetEvidence.closed_frontier e he

theorem frontier_undominated (e f : Triple)
    (he : e.plus+e.minus+6*e.zero = 8) (hf : Admissible f)
    (hp : e.plus ≤ f.plus) (hm : e.minus ≤ f.minus) (hz : e.zero ≤ f.zero) :
    e = f := by
  exact QuartetEvidence.frontier_undominated e f he hf hp hm hz

theorem finite_hitting_bound (p : Triple) (hp : Law p) (W : History → ℝ)
    (hW : ∀ h, 0 ≤ W h)
    (hstep : ∀ h, p.plus * W (.plus :: h) + p.minus * W (.minus :: h) +
      p.zero * W (.zero :: h) ≤ W h)
    (B : ℝ) (hB : 0 < B) (n : ℕ) (h : History) :
    B * hitProb p W B n h ≤ W h := by
  exact QuartetEvidence.finite_hitting_bound p hp W hW hstep B hB n h

theorem anytime_bound (p : Triple) (hp : Null p) (f : History → Triple)
    (hf : ∀ h, Admissible (f h)) (B : ℝ) (hB : 0 < B) :
    anytimeHit p (capital f) B ≤ 1/B := by
  exact QuartetEvidence.anytime_bound p hp f hf B hB

theorem cfn_anytime_bound {a b c d t : ℝ}
    (ha : InUnit a) (hb : InUnit b) (hc : InUnit c) (hd : InUnit d) (ht : InUnit t)
    (f : History → Triple) (hf : ∀ h, Admissible (f h))
    (B : ℝ) (hB : 0 < B) :
    anytimeHit (observedLaw (spectrum13 a b c d t)) (capital f) B ≤ 1/B ∧
    anytimeHit (observedLaw (spectrum14 a b c d t)) (capital f) B ≤ 1/B := by
  exact QuartetEvidence.cfn_anytime_bound ha hb hc hd ht f hf B hB

theorem low_oracle_admissible (p : Triple) (hp : Alternative p)
    (hr : 0 < p.plus+p.minus) : Admissible (lowOracle p) := by
  exact QuartetEvidence.low_oracle_admissible p hp hr

theorem high_oracle_admissible (p : Triple) (hp : Alternative p)
    (hr : 1/4 ≤ p.plus+p.minus) : Admissible (highOracle p) := by
  exact QuartetEvidence.high_oracle_admissible p hp hr

theorem low_oracle_optimal (p e : Triple) (hp : Alternative p) (hpp : Positive p)
    (hr : p.plus+p.minus ≤ 1/4) (he : Admissible e) (hep : Positive e) :
    logGrowth p e ≤ logGrowth p (lowOracle p) := by
  exact QuartetEvidence.low_oracle_optimal p e hp hpp hr he hep

theorem high_oracle_optimal (p e : Triple) (hp : Alternative p) (hpp : Positive p)
    (hr : 1/4 ≤ p.plus+p.minus) (he : Admissible e) (hep : Positive e) :
    logGrowth p e ≤ logGrowth p (highOracle p) := by
  exact QuartetEvidence.high_oracle_optimal p e hp hpp hr he hep

theorem null_growth_nonpositive (p e : Triple) (hp : Null p)
    (he : Admissible e) (hep : Positive e) : logGrowth p e ≤ 0 := by
  exact QuartetEvidence.null_growth_nonpositive p e hp he hep

theorem scaled_alternative (p m r : ℝ) (hp : 0 ≤ p) (hm : 0 ≤ m)
    (horder : m ≤ p) (hr : 0 ≤ r) (hface : r*(p+3*m) ≤ 1/2) :
    Alternative ⟨r*p, r*m, 1-r*p-r*m⟩ := by
  exact QuartetEvidence.scaled_alternative p m r hp hm horder hr hface

theorem boundary_gain :
    Admissible (⟨4, 0, 2/3⟩ : Triple) ∧
    logGrowth (⟨1/2, 0, 1/2⟩ : Triple) ⟨4, 0, 2/3⟩ = Real.log (8/3) / 2 ∧
    Real.log (2:ℝ)/2 < Real.log (8/3)/2 := by
  exact QuartetEvidence.boundary_gain

theorem boundary_sign_bound (w : ℝ) (hw : InUnit w) :
    logGrowth (⟨1/2, 0, 1/2⟩ : Triple) ⟨1+w, 1-w, 1⟩ ≤ Real.log (2:ℝ)/2 := by
  exact QuartetEvidence.boundary_sign_bound w hw

end QuartetEvidenceChallenge
