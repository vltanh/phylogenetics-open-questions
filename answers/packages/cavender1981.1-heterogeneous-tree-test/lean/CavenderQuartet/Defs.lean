module
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic
@[expose] public noncomputable section

namespace CavenderQuartet

open scoped BigOperators

abbrev Pattern := Fin 4 → Bool
abbrev Law := Pattern → ℝ
abbrev Moments := Fin 7 → ℝ
abbrev CycleParameters := Fin 9 → ℝ

inductive Split
  | split12 | split13 | split14
  deriving DecidableEq

def side : Split → Fin 4 → Bool
  | .split12, i => decide (i = 0 ∨ i = 1)
  | .split13, i => decide (i = 0 ∨ i = 2)
  | .split14, i => decide (i = 0 ∨ i = 3)

def sign (b : Bool) : ℝ := if b then 1 else -1

def kernel (f : ℝ) (x y : Bool) : ℝ := (1 + f * sign x * sign y) / 2

def signProducts (x : Pattern) : Moments :=
  ![sign (x 0) * sign (x 1), sign (x 0) * sign (x 2), sign (x 0) * sign (x 3),
    sign (x 1) * sign (x 2), sign (x 1) * sign (x 3), sign (x 2) * sign (x 3),
    ∏ i : Fin 4, sign (x i)]

def moments (L : Law) : Moments := fun i => ∑ x : Pattern, L x * signProducts x i

def isLaw (L : Law) : Prop :=
  (∀ x, 0 ≤ L x) ∧ (∑ x : Pattern, L x) = 1

def isComplementSymmetric (L : Law) : Prop := ∀ x, L (fun i => !(x i)) = L x

def treeLaw (s : Split) (p : Fin 4 → ℝ) (t : ℝ) : Law := fun x =>
  ∑ u : Bool × Bool, (1 / 2 : ℝ) * kernel t u.1 u.2 *
    ∏ i : Fin 4, kernel (p i) (if side s i then u.1 else u.2) (x i)

def pendantIndex (i : Fin 4) : Fin 9 := ⟨i.val, by omega⟩

/-- Coordinate order is four pendants, then a, b, c, d, and g. -/
def cycleLaw (z : CycleParameters) : Law := fun x =>
  ∑ u : Pattern, (1 / 2 : ℝ) * kernel (z 5) (u 1) (u 2) *
    kernel (z 6) (u 2) (u 3) *
    (z 8 * kernel (z 4) (u 1) (u 0) + (1 - z 8) * kernel (z 7) (u 3) (u 0)) *
    ∏ i : Fin 4, kernel (z (pendantIndex i)) (u i) (x i)

def cycleMomentFormula (z : CycleParameters) : Moments :=
  let a := z 4
  let b := z 5
  let c := z 6
  let d := z 7
  let g := z 8
  ![z 0*z 1*(g*a+(1-g)*d*c*b), z 0*z 2*(g*a*b+(1-g)*d*c),
    z 0*z 3*(g*a*b*c+(1-g)*d), z 1*z 2*b, z 1*z 3*b*c, z 2*z 3*c,
    z 0*z 1*z 2*z 3*(g*a*c+(1-g)*b*d)]

def splitIndices : Split → Fin 7 × Fin 7
  | .split12 => (0, 5)
  | .split13 => (1, 4)
  | .split14 => (2, 3)

def respectsSplit (s : Split) (m : Moments) : Prop :=
  m 6 ≤ m (splitIndices s).1 ∧ m 6 ≤ m (splitIndices s).2

def score (m : Moments) : ℝ :=
  m 6 - max (min (m 0) (m 5)) (max (min (m 1) (m 4)) (min (m 2) (m 3)))

def interior (z : CycleParameters) : Prop := ∀ i, z i ∈ Set.Ioo (0 : ℝ) 1

def detectable : CycleParameters :=
  ![99/100, 99/100, 99/100, 99/100, 99/100, 2/5, 7/10, 99/100, 1/6]

def overlap : CycleParameters := ![1/4, 1/4, 1/4, 1/4, 1/2, 1/2, 1/2, 1/2, 1/2]

def highLeaves : Fin 8 → Finset (Fin 4) :=
  ![∅, {0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}, Finset.univ]

def regime (j : Fin 8) : Law :=
  treeLaw .split12 (fun i => if i ∈ highLeaves j then 9/10 else 1/10) (19/20)

def overlapWeights : Fin 8 → ℝ :=
  fun j => (![24683491, 204835, 28885, 249885, 657885, 28885, 592435, 13859] j : ℝ) / 26460160

def mixture (w : Fin 8 → ℝ) : Law := fun x => ∑ j : Fin 8, w j * regime j x

def parameterMatrix : Matrix (Fin 8) (Fin 8) ℝ :=
  fun i j => Fin.cases (1 : ℝ) (fun k => moments (regime j) k) i

def averageMoments {n : ℕ} (L : Fin n → Law) : Moments :=
  fun i => (∑ k, moments (L k) i) / n

def empiricalMoments {n : ℕ} (x : Fin n → Pattern) : Moments :=
  fun i => (∑ k, signProducts (x k) i) / n

def sampleRisk {n : ℕ} (L : Fin n → Law)
    (bad : (Fin n → Pattern) → Prop) : ℝ := by
  classical
  exact ∑ x : Fin n → Pattern, if bad x then ∏ k : Fin n, L k (x k) else 0

def radius (n : ℕ) (alpha : ℝ) : ℝ :=
  Real.sqrt (Real.log (14 / alpha) / (2 * n))

/-- With probability f copy the input, otherwise redraw a sign of mean m. -/
def redraw (m f : ℝ) (x y : Bool) : ℝ :=
  (1 + (f * sign x + (1 - f) * m) * sign y) / 2

def stationary (s : Split) (m : ℝ) (p : Fin 4 → ℝ) (t : ℝ) : Law := fun x =>
  ∑ u : Bool × Bool, (1 + m * sign u.1) / 2 * redraw m t u.1 u.2 *
    ∏ i : Fin 4, redraw m (p i) (if side s i then u.1 else u.2) (x i)

/-- A nonstationary tree with a common internal transition and leaf-specific biases. -/
def drift (z : Pattern) (d : ℝ) : Law := fun x =>
  ∑ u : Bool × Bool, (1 / 2 : ℝ) * kernel (1/2) u.1 u.2 *
    ∏ i : Fin 4, redraw ((1-d) * sign (z i)) d (if side .split12 i then u.1 else u.2) (x i)

/-- The root favors the positive sign. Every branch redraw favors the negative sign. -/
def displaced (z : Pattern) (d : ℝ) : Law := fun x =>
  ∑ u : Bool × Bool, (1 + (1-d)*sign u.1) / 2 * redraw (d-1) (1-d) u.1 u.2 *
    ∏ i : Fin 4, redraw (d-1) (if z i then 1-d else d)
      (if side .split12 i then u.1 else u.2) (x i)

def family (rootOnly : Bool) : Pattern → ℝ → Law :=
  if rootOnly then displaced else drift

def randomizedRisk {n : ℕ} (L : Fin n → Law) (test : (Fin n → Pattern) → ℝ) : ℝ :=
  ∑ x, (∏ i, L i (x i)) * test x

def variableMass (L : Law) : ℝ :=
  ∑ x, if ∀ i, x i = x 0 then 0 else L x

def variableOnly (L : Law) : Law := fun x =>
  (if ∀ i, x i = x 0 then 0 else L x) / variableMass L

end CavenderQuartet
