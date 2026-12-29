import Mathlib

-- BEGIN SHARED DEFINITIONS
noncomputable section
open scoped BigOperators

namespace BookPCA

structure Sample (I K : Type*) where
  x : I → ℝ
  y : I → ℝ
  page : I → K
  weight : I → ℝ

def Nonnegative {I K : Type*} (D : Sample I K) : Prop :=
  (∀ i, 0 ≤ D.y i) ∧ (∀ i, 0 ≤ D.weight i)

def denom (s : ℝ) : ℝ := 1 + s ^ 2

/-- Actual squared book distance from observation i to the signed pair-plane point (X,Z).
Positive Z belongs to page j; negative Z belongs to page k. -/
def pairCost {I K : Type*} [DecidableEq K] (D : Sample I K)
    (j k : K) (X Z : ℝ) (i : I) : ℝ :=
  (X - D.x i) ^ 2 + if D.page i = j then (Z - D.y i) ^ 2
    else if D.page i = k then (Z + D.y i) ^ 2 else (|Z| + D.y i) ^ 2

def foreignProjection (δ y s : ℝ) : ℝ :=
  if s * y ≤ δ then (δ - s * y) / denom s
  else if δ ≤ -(s * y) then (δ + s * y) / denom s else 0

def foreignResidual (δ y s : ℝ) : ℝ :=
  if s * y ≤ δ then (s * δ + y) ^ 2 / denom s
  else if δ ≤ -(s * y) then (s * δ - y) ^ 2 / denom s else δ ^ 2 + y ^ 2

def projection {I K : Type*} [DecidableEq K] (D : Sample I K)
    (j k : K) (b s : ℝ) (i : I) : ℝ :=
  if D.page i = j then (D.x i - b + s * D.y i) / denom s
  else if D.page i = k then (D.x i - b - s * D.y i) / denom s
  else foreignProjection (D.x i - b) (D.y i) s

def residual {I K : Type*} [DecidableEq K] (D : Sample I K)
    (j k : K) (b s : ℝ) (i : I) : ℝ :=
  if D.page i = j then (s * (D.x i - b) - D.y i) ^ 2 / denom s
  else if D.page i = k then (s * (D.x i - b) + D.y i) ^ 2 / denom s
  else foreignResidual (D.x i - b) (D.y i) s

def crossingLoss {I K : Type*} [Fintype I] [DecidableEq K]
    (D : Sample I K) (j k : K) (b s : ℝ) : ℝ :=
  ∑ i, D.weight i * residual D j k b s i

def horizontalLoss {I K : Type*} [Fintype I] [DecidableEq K]
    (D : Sample I K) (j : K) (h : ℝ) : ℝ :=
  ∑ i, D.weight i * (if D.page i = j then (h - D.y i) ^ 2 else (h + D.y i) ^ 2)

def verticalLoss {I K : Type*} [Fintype I] [DecidableEq K]
    (D : Sample I K) (j k : K) (b : ℝ) : ℝ :=
  ∑ i, D.weight i * ((b - D.x i) ^ 2 +
    if D.page i = j ∨ D.page i = k then 0 else D.y i ^ 2)

inductive Side where
  | minus | middle | plus
  deriving DecidableEq, Fintype

def Side.sign : Side → ℝ
  | .minus => -1 | .middle => 0 | .plus => 1

def pieceResidual (δ y s : ℝ) : Side → ℝ
  | .minus => (s * δ - y) ^ 2 / denom s
  | .middle => δ ^ 2 + y ^ 2
  | .plus => (s * δ + y) ^ 2 / denom s

def ValidRegime {I K : Type*} [DecidableEq K] (D : Sample I K)
    (j k : K) (g : I → Side) (b s : ℝ) : Prop := ∀ i,
  if D.page i = j then g i = .minus
  else if D.page i = k then g i = .plus
  else match g i with
    | .minus => D.x i + s * D.y i ≤ b
    | .middle => D.x i - s * D.y i ≤ b ∧ b ≤ D.x i + s * D.y i
    | .plus => b ≤ D.x i - s * D.y i

def canonicalRegime {I K : Type*} [DecidableEq K] (D : Sample I K)
    (j k : K) (b s : ℝ) (i : I) : Side :=
  if D.page i = j then .minus else if D.page i = k then .plus
  else if s * D.y i ≤ D.x i - b then .plus
  else if D.x i - b ≤ -(s * D.y i) then .minus else .middle

structure Moments where
  a0 : ℝ
  a2 : ℝ
  b0 : ℝ
  b1 : ℝ
  b2 : ℝ
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ

def moments {I K : Type*} [Fintype I] (D : Sample I K) (g : I → Side) : Moments where
  a0 := ∑ i, if g i = .middle then D.weight i else 0
  a2 := ∑ i, D.weight i
  b0 := ∑ i, if g i = .middle then D.weight i * D.x i else 0
  b1 := ∑ i, D.weight i * (g i).sign * D.y i
  b2 := ∑ i, D.weight i * D.x i
  c0 := ∑ i, D.weight i * ((if g i = .middle then D.x i ^ 2 else 0) + D.y i ^ 2)
  c1 := 2 * ∑ i, D.weight i * (g i).sign * D.x i * D.y i
  c2 := ∑ i, D.weight i * (D.x i ^ 2 + if g i = .middle then D.y i ^ 2 else 0)

def A (M : Moments) (s : ℝ) : ℝ := M.a0 + M.a2 * s ^ 2

def B (M : Moments) (s : ℝ) : ℝ := M.b0 + M.b1 * s + M.b2 * s ^ 2

def C (M : Moments) (s : ℝ) : ℝ := M.c0 + M.c1 * s + M.c2 * s ^ 2

def quadratic (M : Moments) (b s : ℝ) : ℝ :=
  (A M s * b ^ 2 - 2 * B M s * b + C M s) / denom s

/-- A tagged arrangement line x_i ± s y_i; true is the plus sign. -/
def lineValue {I K : Type*} (D : Sample I K) (t : I × Bool) (s : ℝ) : ℝ :=
  D.x t.1 + (if t.2 then D.y t.1 else -D.y t.1) * s

noncomputable def lowerTags {I K : Type*} [Fintype I] [DecidableEq K]
    (D : Sample I K) (j k : K) (g : I → Side) : Finset (I × Bool) := by
  classical
  exact Finset.univ.filter fun t => D.page t.1 ≠ j ∧ D.page t.1 ≠ k ∧
    ((g t.1 = .minus ∧ t.2 = true) ∨ (g t.1 = .middle ∧ t.2 = false))

noncomputable def upperTags {I K : Type*} [Fintype I] [DecidableEq K]
    (D : Sample I K) (j k : K) (g : I → Side) : Finset (I × Bool) := by
  classical
  exact Finset.univ.filter fun t => D.page t.1 ≠ j ∧ D.page t.1 ≠ k ∧
    ((g t.1 = .plus ∧ t.2 = false) ∨ (g t.1 = .middle ∧ t.2 = true))

def IntervalFeasible {T : Type*} (L U : Finset T) (f : T → ℝ) (b : ℝ) : Prop :=
  (∀ t ∈ L, f t ≤ b) ∧ (∀ t ∈ U, b ≤ f t)

/-- A branch is the stationary intercept or one tagged arrangement boundary. -/
inductive Branch (I : Type*) where
  | stationary
  | boundary (tag : I × Bool)
  deriving DecidableEq, Fintype

def branchIntercept {I K : Type*} (D : Sample I K) (M : Moments)
    (br : Branch I) (s : ℝ) : ℝ :=
  match br with
  | .stationary => B M s / A M s
  | .boundary t => lineValue D t s

end BookPCA
end
-- END SHARED DEFINITIONS
