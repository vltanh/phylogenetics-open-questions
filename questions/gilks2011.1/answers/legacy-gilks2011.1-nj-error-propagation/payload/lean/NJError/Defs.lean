import Mathlib

/-! Standard NJ reduction and its finite, independent-coordinate coefficient model.
The noise coordinates are unordered original taxon pairs. In an active forest,
the cross-cluster block and the two final-split blocks have disjoint coordinates.
`coefficients` lists those three blocks, in that order. No probability law or
topology correctness is assumed. Statistical uses require a fixed history.
-/

-- BEGIN SHARED DEFINITIONS
namespace NJError

open scoped BigOperators Matrix

noncomputable section

inductive Shape where
  | leaf
  | node (left right : Shape)
  deriving DecidableEq

inductive Tree (α : Type) where
  | leaf (label : α)
  | node (left right : Tree α)

def average {α : Type} (f : α → ℝ) : Tree α → ℝ
  | .leaf a => f a
  | .node a b => (average f a + average f b) / 2

def mean {α : Type} (d : α → α → ℝ) (a b : Tree α) : ℝ :=
  average (fun i => average (d i) b) a

def correction {α : Type} (d : α → α → ℝ) : Tree α → ℝ
  | .leaf _ => 0
  | .node a b => mean d a b / 2

def reduced {α : Type} (d : α → α → ℝ) (a b : Tree α) : ℝ :=
  mean d a b - correction d a - correction d b

def mass : List ℝ → ℝ
  | [] => 0
  | x :: xs => x + mass xs

def energy : List ℝ → ℝ
  | [] => 0
  | x :: xs => x ^ 2 + energy xs

def absoluteMass : List ℝ → ℝ
  | [] => 0
  | x :: xs => |x| + absoluteMass xs

def scale (r : ℝ) : List ℝ → List ℝ
  | [] => []
  | x :: xs => r * x :: scale r xs

def cross : List ℝ → List ℝ → List ℝ
  | [], _ => []
  | x :: xs, ys => scale x ys ++ cross xs ys

def weights : Shape → List ℝ
  | .leaf => [1]
  | .node a b => scale (1 / 2) (weights a ++ weights b)

def negativeCorrection : Shape → List ℝ
  | .leaf => []
  | .node a b => scale (-(1 / 2)) (cross (weights a) (weights b))

def coefficients (a b : Shape) : List ℝ :=
  cross (weights a) (weights b) ++ negativeCorrection a ++ negativeCorrection b

def q : Shape → ℝ
  | .leaf => 1
  | .node a b => (q a + q b) / 4

def v : Shape → ℝ
  | .leaf => 0
  | .node a b => q a * q b / 4

def composite : Shape → ℝ
  | .leaf => 0
  | .node _ _ => 1

def variance (a b : Shape) : ℝ := q a * q b + v a + v b

def budget (ρ : ℝ) (cs : List ℝ) : ℝ :=
  (1 - ρ) * energy cs + ρ * (absoluteMass cs) ^ 2

def dot : List ℝ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | c :: cs, f => c * f 0 + dot cs (fun i => f (i + 1))

def noiseSign : List ℝ → ℕ → ℝ
  | [], _ => 0
  | c :: _, 0 => if 0 ≤ c then 1 else -1
  | _ :: cs, n + 1 => noiseSign cs n

/-- Upper-triangular evaluation of a symmetric covariance form. -/
def quadratic : List ℝ → (ℕ → ℕ → ℝ) → ℝ
  | [], _ => 0
  | c :: cs, k => c ^ 2 * k 0 0 +
      2 * c * dot cs (fun j => k 0 (j + 1)) +
      quadratic cs (fun i j => k (i + 1) (j + 1))

/-- Unit marginal variance bound and absolute off-diagonal covariance cap. -/
def CovarianceBound (k : ℕ → ℕ → ℝ) (ρ : ℝ) : Prop :=
  (∀ i, k i i ≤ 1) ∧ (∀ i j, i ≠ j → |k i j| ≤ ρ)

def balanced : ℕ → Shape
  | 0 => .leaf
  | n + 1 => .node (balanced n) (balanced n)

def comb : ℕ → Shape
  | 0 => .leaf
  | n + 1 => .node (comb n) .leaf

def cherry : Shape := .node .leaf .leaf

/-- PSD factorization attaining the absolute-correlation envelope. Its six
coordinates are the four cross-cherry pairs and the two within-cherry pairs. -/
def witnessVariance (ρ : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  (1 - ρ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 +
    x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2) +
  ρ * (x 0 + x 1 + x 2 + x 3 - x 4 - x 5) ^ 2

def cherryVector : Fin 6 → ℝ := ![1/4, 1/4, 1/4, 1/4, -(1/2), -(1/2)]

def witnessSign (i : Fin 6) : ℝ := if i.val < 4 then 1 else -1

def witnessKernel (ρ : ℝ) (i j : Fin 6) : ℝ :=
  (if i = j then 1 - ρ else 0) + ρ * witnessSign i * witnessSign j

def erase {α : Type} : Tree α → Shape
  | .leaf _ => .leaf
  | .node a b => .node (erase a) (erase b)

/-- A term stores its coefficient and its original-distance value. -/
def termScale (r : ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | (c, x) :: xs => (r * c, x) :: termScale r xs

def leafTerms {α : Type} (f : α → ℝ) : Tree α → List (ℝ × ℝ)
  | .leaf i => [(1, f i)]
  | .node a b => termScale (1 / 2) (leafTerms f a ++ leafTerms f b)

def meanTerms {α : Type} (d : α → α → ℝ) : Tree α → Tree α → List (ℝ × ℝ)
  | .leaf i, b => leafTerms (d i) b
  | .node a b, c => termScale (1 / 2) (meanTerms d a c ++ meanTerms d b c)

def correctionTerms {α : Type} (d : α → α → ℝ) : Tree α → List (ℝ × ℝ)
  | .leaf _ => []
  | .node a b => termScale (-(1 / 2)) (meanTerms d a b)

def reducedTerms {α : Type} (d : α → α → ℝ) (a b : Tree α) : List (ℝ × ℝ) :=
  meanTerms d a b ++ correctionTerms d a ++ correctionTerms d b

def termValue : List (ℝ × ℝ) → ℝ
  | [] => 0
  | (c, x) :: xs => c * x + termValue xs

def termCoefficients : List (ℝ × ℝ) → List ℝ
  | [] => []
  | (c, _) :: xs => c :: termCoefficients xs

end

end NJError
-- END SHARED DEFINITIONS
