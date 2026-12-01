import Mathlib

/-! Independent specification; deliberate theorem holes. -/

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

namespace NJErrorChallenge
open NJError
open scoped BigOperators Matrix
noncomputable section

theorem nj_identity {α : Type} (d : α → α → ℝ) (a b c : NJError.Tree α) :
    reduced d (.node a b) c =
      (reduced d a c + reduced d b c - reduced d a b) / 2 := by
  sorry

theorem reduced_linear {α : Type} (r s : ℝ) (d e : α → α → ℝ) (a b : NJError.Tree α) :
    reduced (fun i j => r * d i j + s * e i j) a b =
      r * reduced d a b + s * reduced e a b := by
  sorry

theorem reduced_expansion {α : Type} (d : α → α → ℝ) (a b : NJError.Tree α) :
    termValue (reducedTerms d a b) = reduced d a b ∧
    termCoefficients (reducedTerms d a b) = coefficients (erase a) (erase b) := by
  sorry

theorem nj_uniform_bound {α : Type} (d : α → α → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (h : ∀ i j, |d i j| ≤ ε) (a b : NJError.Tree α) :
    |reduced d a b| ≤ 2 * ε := by
  sorry

theorem coefficient_mass (a b : Shape) :
    absoluteMass (coefficients a b) = 1 + composite a / 2 + composite b / 2 := by
  sorry

theorem coefficient_energy (a b : Shape) :
    energy (coefficients a b) = variance a b := by
  sorry

theorem infinity_sharp (a b : Shape) :
    (∀ i, |noiseSign (coefficients a b) i| ≤ 1) ∧
    dot (coefficients a b) (noiseSign (coefficients a b)) =
      1 + composite a / 2 + composite b / 2 := by
  sorry

theorem variance_bound (a d : Shape) (h : a ≠ .leaf ∨ d ≠ .leaf) :
    variance a d ≤ 3 / 4 := by
  sorry

theorem singleton_variance : variance .leaf .leaf = 1 := by
  sorry

theorem cherry_leaf_variance : variance cherry .leaf = 3 / 4 := by
  sorry

theorem quadratic_bound (cs : List ℝ) (k : ℕ → ℕ → ℝ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (h : CovarianceBound k ρ) : quadratic cs k ≤ budget ρ cs := by
  sorry

theorem quadratic_identity (cs : List ℝ) :
    quadratic cs (fun i j => if i = j then 1 else 0) = energy cs := by
  sorry

theorem budget_bound (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (a b : Shape) (h : a ≠ .leaf ∨ b ≠ .leaf) :
    budget ρ (coefficients a b) ≤ 3 / 4 + 13 * ρ / 4 := by
  sorry

theorem cherry_exact (ρ : ℝ) :
    budget ρ (coefficients cherry cherry) = 3 / 4 + 13 * ρ / 4 := by
  sorry

theorem correlation_threshold (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (∀ a b : Shape, a ≠ .leaf ∨ b ≠ .leaf →
      budget ρ (coefficients a b) ≤ 1) ↔ ρ ≤ 1 / 13 := by
  sorry

theorem witness_psd (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (x : Fin 6 → ℝ) :
    0 ≤ witnessVariance ρ x := by
  sorry

theorem witness_attains (ρ : ℝ) :
    witnessVariance ρ cherryVector = 3 / 4 + 13 * ρ / 4 := by
  sorry

theorem witness_diagonal (ρ : ℝ) (i : Fin 6) : witnessKernel ρ i i = 1 := by
  sorry

theorem witness_offdiagonal (ρ : ℝ) (hρ : 0 ≤ ρ) (i j : Fin 6) (hij : i ≠ j) :
    |witnessKernel ρ i j| = ρ := by
  sorry

theorem witness_quadratic (ρ : ℝ) (x : Fin 6 → ℝ) :
    (∑ i : Fin 6, ∑ j : Fin 6, x i * x j * witnessKernel ρ i j) =
      witnessVariance ρ x := by
  sorry

theorem balanced_q (n : ℕ) : q (balanced n) = (1 / 2 : ℝ) ^ n := by
  sorry

theorem balanced_v (n : ℕ) :
    v (balanced (n + 1)) = (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n / 4 := by
  sorry

theorem balanced_pair_variance (n : ℕ) :
    variance (balanced (n + 1)) (balanced (n + 1)) =
      (3 / 4 : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 2 := by
  sorry

theorem comb_q (n : ℕ) : q (comb n) = 1 / 3 + (2 / 3 : ℝ) * (1 / 4 : ℝ) ^ n := by
  sorry

theorem comb_v (n : ℕ) :
    v (comb (n + 1)) = 1 / 12 + (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ n := by
  sorry

theorem comb_persistent (n : ℕ) : 5 / 12 ≤ variance (comb (n + 1)) .leaf := by
  sorry

theorem variance_change (a b d : Shape) :
    variance (.node a b) d - variance a d =
      ((q b - 3 * q a) * q d + q a * q b) / 4 - v a := by
  sorry

theorem dissipation_iff (a b d : Shape) :
    variance (.node a b) d ≤ variance a d ↔
      (q b - 3 * q a) * q d + q a * q b ≤ 4 * v a := by
  sorry

theorem nonmonotone :
    variance (balanced 2) .leaf = 5 / 16 ∧
    variance (.node (balanced 2) .leaf) .leaf = 3 / 8 ∧
    variance (balanced 2) .leaf < variance (.node (balanced 2) .leaf) .leaf := by
  sorry

end

end NJErrorChallenge
