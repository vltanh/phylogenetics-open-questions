import Mathlib

set_option autoImplicit false

/-! Canonical definitions. No result-bearing hypotheses occur in these definitions. -/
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
