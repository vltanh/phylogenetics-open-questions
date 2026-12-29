import Mathlib

set_option autoImplicit false

-- BEGIN SHARED DEFINITIONS
noncomputable section

namespace QuartetEvidence

inductive Outcome where
  | plus | minus | zero
  deriving DecidableEq, Fintype

@[ext] structure Triple where
  plus : ℝ
  minus : ℝ
  zero : ℝ
  deriving DecidableEq

def Triple.at (p : Triple) : Outcome → ℝ
  | .plus => p.plus
  | .minus => p.minus
  | .zero => p.zero

def expectation (p e : Triple) : ℝ :=
  p.plus * e.plus + p.minus * e.minus + p.zero * e.zero

def Law (p : Triple) : Prop :=
  0 ≤ p.plus ∧ 0 ≤ p.minus ∧ 0 ≤ p.zero ∧ p.plus + p.minus + p.zero = 1

def Nonnegative (e : Triple) : Prop :=
  0 ≤ e.plus ∧ 0 ≤ e.minus ∧ 0 ≤ e.zero

def Positive (e : Triple) : Prop :=
  0 < e.plus ∧ 0 < e.minus ∧ 0 < e.zero

def Null (p : Triple) : Prop :=
  Law p ∧ p.plus ≤ p.minus ∧ 3 * p.plus + p.minus ≤ 1 / 2

def Alternative (p : Triple) : Prop :=
  Law p ∧ p.minus ≤ p.plus ∧ p.plus + 3 * p.minus ≤ 1 / 2

def Admissible (e : Triple) : Prop :=
  Nonnegative e ∧ e.zero ≤ 1 ∧
    e.plus + e.minus + 6 * e.zero ≤ 8 ∧ e.minus + e.zero ≤ 2

def Universal (e : Triple) : Prop :=
  Nonnegative e ∧ ∀ p : Triple, Null p → expectation p e ≤ 1

def identity : Triple := ⟨1, 1, 1⟩
def vertexZero : Triple := ⟨0, 0, 1⟩
def vertexBalanced : Triple := ⟨1 / 8, 1 / 8, 3 / 4⟩
def vertexNegative : Triple := ⟨0, 1 / 2, 1 / 2⟩

def nullLaw (s t u : ℝ) : Triple :=
  let p := ((1 - s * t)^2 - u * (s - t)^2) / 8
  let m := ((1 + s * t)^2 - u * (s + t)^2) / 8
  ⟨p, m, 1 - p - m⟩

def alternativeLaw (s t u : ℝ) : Triple :=
  let p := nullLaw s t u
  ⟨p.minus, p.plus, p.zero⟩

def InUnit (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

abbrev Pattern := Bool × Bool × Bool
abbrev Edges := Bool × Bool × Bool × Bool × Bool

def spin (x : Bool) : ℝ := if x then -1 else 1
def flipMass (a : ℝ) (x : Bool) : ℝ := if x then (1 - a) / 2 else (1 + a) / 2

def edgeMass (a b c d t : ℝ) (z : Edges) : ℝ :=
  flipMass a z.1 * flipMass b z.2.1 * flipMass c z.2.2.1 *
    flipMass d z.2.2.2.1 * flipMass t z.2.2.2.2

def edgePattern (z : Edges) : Pattern :=
  (Bool.xor z.1 z.2.1,
   Bool.xor (Bool.xor z.1 z.2.2.2.2) z.2.2.1,
   Bool.xor (Bool.xor z.1 z.2.2.2.2) z.2.2.2.1)

def rawPatternMass (a b c d t : ℝ) (x : Pattern) : ℝ :=
  ∑ z : Edges, if edgePattern z = x then edgeMass a b c d t z else 0

structure Spectrum where
  q12 : ℝ
  q13 : ℝ
  q14 : ℝ
  q23 : ℝ
  q24 : ℝ
  q34 : ℝ
  q1234 : ℝ

def fourierMass (q : Spectrum) (x : Pattern) : ℝ :=
  (1 + q.q12 * spin x.1 + q.q13 * spin x.2.1 + q.q14 * spin x.2.2 +
    q.q23 * spin x.1 * spin x.2.1 + q.q24 * spin x.1 * spin x.2.2 +
    q.q34 * spin x.2.1 * spin x.2.2 +
    q.q1234 * spin x.1 * spin x.2.1 * spin x.2.2) / 8

def spectrum12 (a b c d t : ℝ) : Spectrum :=
  ⟨a*b, a*c*t, a*d*t, b*c*t, b*d*t, c*d, a*b*c*d⟩
def spectrum13 (a b c d t : ℝ) : Spectrum :=
  ⟨a*b*t, a*c, a*d*t, b*c*t, b*d, c*d*t, a*b*c*d⟩
def spectrum14 (a b c d t : ℝ) : Spectrum :=
  ⟨a*b*t, a*c*t, a*d, b*c, b*d*t, c*d*t, a*b*c*d⟩

/-- Symmetrized contrast, normalized so its values are -1, 0, and 1. -/
def contrast (x y : Pattern) : ℝ :=
  (spin y.2.2 - spin x.2.2) *
    (spin x.1 * spin y.2.1 - spin x.2.1 * spin y.1) / 4

def score (x y : Pattern) : Outcome :=
  if contrast x y = 1 then .plus else
    if contrast x y = -1 then .minus else .zero

def observedProb (q : Spectrum) (z : Outcome) : ℝ :=
  ∑ x : Pattern, ∑ y : Pattern,
    if score x y = z then fourierMass q x * fourierMass q y else 0

def observedLaw (q : Spectrum) : Triple :=
  ⟨observedProb q .plus, observedProb q .minus, observedProb q .zero⟩

def lowOracle (p : Triple) : Triple :=
  ⟨2 * p.plus / (p.plus + p.minus), 2 * p.minus / (p.plus + p.minus), 1⟩
def highOracle (p : Triple) : Triple :=
  ⟨8 * p.plus, 8 * p.minus, 4 * p.zero / 3⟩

def logGrowth (p e : Triple) : ℝ :=
  p.plus * Real.log e.plus + p.minus * Real.log e.minus + p.zero * Real.log e.zero

abbrev History := List Outcome

def capital (f : History → Triple) : History → ℝ
  | [] => 1
  | z :: h => capital f h * (f h).at z

/-- Exact finite-horizon probability of hitting the threshold, from a history. -/
noncomputable def hitProb (p : Triple) (W : History → ℝ) (B : ℝ) : ℕ → History → ℝ
  | 0, h => if B ≤ W h then 1 else 0
  | n + 1, h => if B ≤ W h then 1 else
      p.plus * hitProb p W B n (.plus :: h) +
      p.minus * hitProb p W B n (.minus :: h) +
      p.zero * hitProb p W B n (.zero :: h)

noncomputable def anytimeHit (p : Triple) (W : History → ℝ) (B : ℝ) : ℝ :=
  sSup (Set.range (fun n : ℕ => hitProb p W B n []))

end QuartetEvidence
-- END SHARED DEFINITIONS

namespace QuartetEvidenceChallenge
open QuartetEvidence

theorem raw_eq_fourier (a b c d t : ℝ) (x : Pattern) :
    rawPatternMass a b c d t x = fourierMass (spectrum12 a b c d t) x := by
  sorry

theorem raw13_eq_fourier (a b c d t : ℝ) (x : Pattern) :
    rawPatternMass a c b d t (x.2.1, x.1, x.2.2) =
      fourierMass (spectrum13 a b c d t) x := by
  sorry

theorem raw14_eq_fourier (a b c d t : ℝ) (x : Pattern) :
    rawPatternMass a d b c t (x.2.2, x.1, x.2.1) =
      fourierMass (spectrum14 a b c d t) x := by
  sorry

theorem contrast_ternary (x y : Pattern) :
    contrast x y = -1 ∨ contrast x y = 0 ∨ contrast x y = 1 := by
  sorry

theorem observed_plus (q : Spectrum) :
    observedProb q .plus =
      (1 + q.q1234^2 - q.q14^2 - q.q23^2 +
        2 * (q.q12 * q.q34 - q.q13 * q.q24)) / 8 := by
  sorry

theorem observed_minus (q : Spectrum) :
    observedProb q .minus =
      (1 + q.q1234^2 - q.q14^2 - q.q23^2 -
        2 * (q.q12 * q.q34 - q.q13 * q.q24)) / 8 := by
  sorry

theorem observed_zero (q : Spectrum) :
    observedProb q .zero =
      1 - (1 + q.q1234^2 - q.q14^2 - q.q23^2) / 4 := by
  sorry

theorem observed_correct_split (a b c d t : ℝ) :
    observedLaw (spectrum12 a b c d t) = alternativeLaw (a*d) (b*c) (t^2) := by
  sorry

theorem observed_wrong_split (a b c d t : ℝ) :
    observedLaw (spectrum13 a b c d t) = nullLaw (a*d) (b*c) (t^2) := by
  sorry

theorem observed_third_split (a b c d t : ℝ) :
    observedLaw (spectrum14 a b c d t) = nullLaw (a*d) (b*c) 1 := by
  sorry

theorem signal_formula (a b c d t : ℝ) :
    (observedLaw (spectrum12 a b c d t)).plus -
      (observedLaw (spectrum12 a b c d t)).minus = a*b*c*d*(1-t^2)/2 := by
  sorry

theorem activity_formula (a b c d t : ℝ) :
    (observedLaw (spectrum12 a b c d t)).plus +
      (observedLaw (spectrum12 a b c d t)).minus =
        (1 + (a*b*c*d)^2 - (a*d*t)^2 - (b*c*t)^2)/4 := by
  sorry

theorem null_law_in_triangle {s t u : ℝ}
    (hs : InUnit s) (ht : InUnit t) (hu : InUnit u) : Null (nullLaw s t u) := by
  sorry

theorem null_vertices :
    nullLaw 1 1 1 = vertexZero ∧
    nullLaw 0 0 0 = vertexBalanced ∧
    nullLaw 1 1 0 = vertexNegative := by
  sorry

theorem null_convex_coefficients (p : Triple) (hp : Null p) :
    0 ≤ 1-6*p.plus-2*p.minus ∧ 0 ≤ 8*p.plus ∧
    0 ≤ 2*(p.minus-p.plus) ∧
    (1-6*p.plus-2*p.minus) + 8*p.plus + 2*(p.minus-p.plus) = 1 ∧
    ∀ e : Triple, expectation p e =
      (1-6*p.plus-2*p.minus) * expectation vertexZero e +
      (8*p.plus) * expectation vertexBalanced e +
      (2*(p.minus-p.plus)) * expectation vertexNegative e := by
  sorry

theorem admissible_iff_universal (e : Triple) : Admissible e ↔ Universal e := by
  sorry

theorem actual_family_iff (e : Triple) :
    (Nonnegative e ∧ ∀ s t u : ℝ, InUnit s → InUnit t → InUnit u →
      expectation (nullLaw s t u) e ≤ 1) ↔ Admissible e := by
  sorry

theorem closed_frontier (e : Triple) (he : Admissible e) :
    Admissible ⟨8-e.minus-6*e.zero, e.minus, e.zero⟩ ∧
    e.plus ≤ 8-e.minus-6*e.zero := by
  sorry

theorem frontier_undominated (e f : Triple)
    (he : e.plus+e.minus+6*e.zero = 8) (hf : Admissible f)
    (hp : e.plus ≤ f.plus) (hm : e.minus ≤ f.minus) (hz : e.zero ≤ f.zero) :
    e = f := by
  sorry

theorem finite_hitting_bound (p : Triple) (hp : Law p) (W : History → ℝ)
    (hW : ∀ h, 0 ≤ W h)
    (hstep : ∀ h, p.plus * W (.plus :: h) + p.minus * W (.minus :: h) +
      p.zero * W (.zero :: h) ≤ W h)
    (B : ℝ) (hB : 0 < B) (n : ℕ) (h : History) :
    B * hitProb p W B n h ≤ W h := by
  sorry

theorem anytime_bound (p : Triple) (hp : Null p) (f : History → Triple)
    (hf : ∀ h, Admissible (f h)) (B : ℝ) (hB : 0 < B) :
    anytimeHit p (capital f) B ≤ 1/B := by
  sorry

theorem cfn_anytime_bound {a b c d t : ℝ}
    (ha : InUnit a) (hb : InUnit b) (hc : InUnit c) (hd : InUnit d) (ht : InUnit t)
    (f : History → Triple) (hf : ∀ h, Admissible (f h))
    (B : ℝ) (hB : 0 < B) :
    anytimeHit (observedLaw (spectrum13 a b c d t)) (capital f) B ≤ 1/B ∧
    anytimeHit (observedLaw (spectrum14 a b c d t)) (capital f) B ≤ 1/B := by
  sorry

theorem low_oracle_admissible (p : Triple) (hp : Alternative p)
    (hr : 0 < p.plus+p.minus) : Admissible (lowOracle p) := by
  sorry

theorem high_oracle_admissible (p : Triple) (hp : Alternative p)
    (hr : 1/4 ≤ p.plus+p.minus) : Admissible (highOracle p) := by
  sorry

theorem low_oracle_optimal (p e : Triple) (hp : Alternative p) (hpp : Positive p)
    (hr : p.plus+p.minus ≤ 1/4) (he : Admissible e) (hep : Positive e) :
    logGrowth p e ≤ logGrowth p (lowOracle p) := by
  sorry

theorem high_oracle_optimal (p e : Triple) (hp : Alternative p) (hpp : Positive p)
    (hr : 1/4 ≤ p.plus+p.minus) (he : Admissible e) (hep : Positive e) :
    logGrowth p e ≤ logGrowth p (highOracle p) := by
  sorry

theorem null_growth_nonpositive (p e : Triple) (hp : Null p)
    (he : Admissible e) (hep : Positive e) : logGrowth p e ≤ 0 := by
  sorry

theorem scaled_alternative (p m r : ℝ) (hp : 0 ≤ p) (hm : 0 ≤ m)
    (horder : m ≤ p) (hr : 0 ≤ r) (hface : r*(p+3*m) ≤ 1/2) :
    Alternative ⟨r*p, r*m, 1-r*p-r*m⟩ := by
  sorry

theorem boundary_gain :
    Admissible (⟨4, 0, 2/3⟩ : Triple) ∧
    logGrowth (⟨1/2, 0, 1/2⟩ : Triple) ⟨4, 0, 2/3⟩ = Real.log (8/3) / 2 ∧
    Real.log (2:ℝ)/2 < Real.log (8/3)/2 := by
  sorry

theorem boundary_sign_bound (w : ℝ) (hw : InUnit w) :
    logGrowth (⟨1/2, 0, 1/2⟩ : Triple) ⟨1+w, 1-w, 1⟩ ≤ Real.log (2:ℝ)/2 := by
  sorry

end QuartetEvidenceChallenge
