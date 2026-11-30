import Mathlib

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace GaussianSupport

abbrev Pattern := Fin 16
abbrev Topology := Fin 3

/-- Binary patterns in lexicographic order. -/
def patterns : Pattern → Bool × Bool × Bool × Bool :=
  ![(false, false, false, false), (false, false, false, true),
    (false, false, true, false), (false, false, true, true),
    (false, true, false, false), (false, true, false, true),
    (false, true, true, false), (false, true, true, true),
    (true, false, false, false), (true, false, false, true),
    (true, false, true, false), (true, false, true, true),
    (true, true, false, false), (true, true, false, true),
    (true, true, true, false), (true, true, true, true)]

/-- The 50-site data set; every pattern is present. -/
def counts : Pattern → ℕ := ![5, 3, 3, 4, 3, 2, 2, 3, 3, 2, 2, 3, 4, 3, 3, 5]

/-- CFN transition probability in fidelity coordinates. -/
def transition (a : ℝ) (u v : Bool) : ℝ :=
  if u = v then (1 + a) / 2 else (1 - a) / 2

/-- Direct summation over the two binary internal states, root distribution uniform. -/
def rawCFN (a x : ℝ) (b₁ b₂ b₃ b₄ : Bool) : ℝ :=
  (transition x false false * transition a false b₁ * transition a false b₂ *
      transition a false b₃ * transition a false b₄ +
   transition x false true * transition a false b₁ * transition a false b₂ *
      transition a true b₃ * transition a true b₄ +
   transition x true false * transition a true b₁ * transition a true b₂ *
      transition a false b₃ * transition a false b₄ +
   transition x true true * transition a true b₁ * transition a true b₂ *
      transition a true b₃ * transition a true b₄) / 2

/-- Topologies 0,1,2 have splits 12|34, 13|24, 14|23 respectively. -/
def cfnProbability (a x : ℝ) (t : Topology) (p : Pattern) : ℝ :=
  let b := patterns p
  ![rawCFN a x b.1 b.2.1 b.2.2.1 b.2.2.2,
    rawCFN a x b.1 b.2.2.1 b.2.1 b.2.2.2,
    rawCFN a x b.1 b.2.2.2 b.2.1 b.2.2.1] t

/-- The same CFN family with squared pendant fidelity 1/5, written rationally. -/
def probability (t : Topology) (x : ℝ) (p : Pattern) : ℝ :=
  let c := (9 + 5 * x) / 100
  let a := (9 - 5 * x) / 100
  let b : ℝ := 4 / 100
  let s : ℝ := 6 / 100
  ![![c, s, s, a, s, b, b, s, s, b, b, s, a, s, s, c],
    ![c, s, s, b, s, a, b, s, s, b, a, s, b, s, s, c],
    ![c, s, s, b, s, b, a, s, s, a, b, s, b, s, s, c]] t p

def dataLikelihood (t : Topology) (x : ℝ) : ℝ :=
  ∏ p : Pattern, probability t x p ^ counts p

/-- The omitted factor is positive, common to every topology and every x. -/
def commonScale : ℝ := 6 ^ 24 / 100 ^ 50

def likelihood₀ (x : ℝ) : ℝ := (9 + 5 * x) ^ 10 * (9 - 5 * x) ^ 8 * 4 ^ 8
def likelihood₁ (x : ℝ) : ℝ := (9 + 5 * x) ^ 10 * (9 - 5 * x) ^ 4 * 4 ^ 12
def likelihood (t : Topology) (x : ℝ) : ℝ :=
  ![likelihood₀ x, likelihood₁ x, likelihood₁ x] t

def peak₀ : ℝ := 10995116277760000000000
def peak₁ : ℝ := 982550754314370479554560000000000 / 678223072849
def peak : Topology → ℝ := ![peak₀, peak₁, peak₁]
def mode : Topology → ℝ := ![1 / 5, 27 / 35, 27 / 35]

/-- Uniform internal fidelity and equal topology priors. -/
def evidence (t : Topology) : ℝ := ∫ x in (0 : ℝ)..1, likelihood t x

def mass₀ : ℝ := 341754296513233838738571264 / 46189
def mass₁ : ℝ := 3236057482560139593515008 / 3003

def profileSupport (t : Topology) : ℝ := peak t / ∑ j : Topology, peak j
def posteriorSupport (t : Topology) : ℝ := evidence t / ∑ j : Topology, evidence j

/-- Multiplicative error at most 1/40, relative to a positive reference value. -/
def RelativeApprox (reference approximate : ℝ) : Prop :=
  (39 / 40 : ℝ) * reference ≤ approximate ∧ approximate ≤ (41 / 40 : ℝ) * reference

end GaussianSupport
