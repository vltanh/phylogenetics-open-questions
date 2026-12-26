import Mathlib

/-!
# Independent population-rate mixtures

All rates in this project are decay rates of one nonconstant substitution
eigenmode. For JC69, `rate = 4 * mutationRate / 3`.
The formulas integrate the continuous exponential coalescent waiting time.
Only the remaining, finite, rate environment is summed explicitly.
-/

noncomputable section

namespace RandomRates

open scoped BigOperators

structure RateLaw (n : ℕ) where
  weight : Fin (n + 1) → ℝ
  rate : Fin (n + 1) → ℝ
  weight_pos : ∀ i, 0 < weight i
  weight_sum : ∑ i, weight i = 1
  rate_nonneg : ∀ i, 0 ≤ rate i

def mean {n : ℕ} (L : RateLaw n) (f : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i, L.weight i * f i

def pass (r t : ℝ) : ℝ := Real.exp (-r * t)

def survive (c r t : ℝ) : ℝ := Real.exp (-(c + 2 * r) * t)

def equilibrium (c r : ℝ) : ℝ := c / (c + 2 * r)

def singleNext (c r t F : ℝ) : ℝ :=
  equilibrium c r * (1 - survive c r t) + survive c r t * F

def edgePass {n : ℕ} (L : RateLaw n) (t : ℝ) : ℝ :=
  mean L (fun i => pass (L.rate i) t)

def edgeSecond {n : ℕ} (L : RateLaw n) (t : ℝ) : ℝ :=
  mean L (fun i => (pass (L.rate i) t) ^ 2)

def nextFactor {n : ℕ} (L : RateLaw n) (c t F : ℝ) : ℝ :=
  mean L (fun i => singleNext c (L.rate i) t F)

def rootFactor {n : ℕ} (L : RateLaw n) (c : ℝ) : ℝ :=
  mean L (fun i => equilibrium c (L.rate i))

structure Edge (n : ℕ) where
  law : RateLaw n
  coal : ℝ
  time : ℝ
  coal_pos : 0 < coal
  time_nonneg : 0 ≤ time

def edgeUpdate {n : ℕ} (e : Edge n) (F : ℝ) : ℝ :=
  nextFactor e.law e.coal e.time F

def edgeAttenuation {n : ℕ} (e : Edge n) : ℝ := edgePass e.law e.time

/-- The ancestry is listed from the youngest population towards the root. -/
def ancestralFactor {n : ℕ} : List (Edge n) → ℝ → ℝ
  | [], root => root
  | e :: es, root => edgeUpdate e (ancestralFactor es root)

/-- Explicit independent finite-environment expectation below the MRCA. -/
def pathExpectation {n : ℕ} : List (Edge n) → ℝ → ℝ
  | [], z => z
  | e :: es, z => mean e.law (fun i => pass (e.law.rate i) e.time * pathExpectation es z)

def pathAttenuation {n : ℕ} : List (Edge n) → ℝ
  | [] => 1
  | e :: es => edgeAttenuation e * pathAttenuation es

/-- The two descendant paths have disjoint populations; the third path starts at
their MRCA. This is the projected two-lineage MSC experiment. -/
def pairExpectation {n : ℕ} (left right ancestry : List (Edge n)) (root : ℝ) : ℝ :=
  pathExpectation left (pathExpectation right (ancestralFactor ancestry root))

def edgeLength (g child parent : ℝ) : ℝ :=
  -Real.log g + (Real.log child - Real.log parent) / 2

def jcDistance (q : ℝ) : ℝ := -(3 / 4 : ℝ) * Real.log q

/-- A path from an internal vertex downwards, storing attenuation and potential
of each new child. At a sampled leaf the final potential is 1. -/
def metricPathLength : ℝ → List (ℝ × ℝ) → ℝ
  | _, [] => 0
  | parent, (g, child) :: es => edgeLength g child parent + metricPathLength child es

def metricPathProduct : List (ℝ × ℝ) → ℝ
  | [] => 1
  | (g, _) :: es => g * metricPathProduct es

def metricPathFinal : ℝ → List (ℝ × ℝ) → ℝ
  | parent, [] => parent
  | _, (_, child) :: es => metricPathFinal child es

def PositiveAttenuations (es : List (ℝ × ℝ)) : Prop := ∀ x ∈ es, 0 < x.1

/-- Construct the metric coordinates along an actual MRCA-to-leaf path.
The final edge ends in one sampled lineage, so its child potential is 1. -/
def decoratePath {n : ℕ} : List (Edge n) → ℝ → List (ℝ × ℝ)
  | [], _ => []
  | [e], _ => [(edgeAttenuation e, 1)]
  | e :: f :: es, parent =>
      (edgeAttenuation e, edgeUpdate e parent) :: decoratePath (f :: es) (edgeUpdate e parent)

/-- Probability of an event under a finite law. This covers any finite alignment
alphabet, including unequal locus lengths. -/
def finiteProb {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (A : Ω → Prop) : ℝ := by
  classical
  exact ∑ x, if A x then p x else 0

end RandomRates
