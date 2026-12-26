module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
@[expose] public noncomputable section
namespace FragmentRates
open Polynomial Finset

abbrev Poly := Polynomial ℝ
abbrev Table := Polynomial Poly

structure Block where
  last : ℕ
  val : ℕ → ℝ
  live : ∀ i ≤ last, val i ≠ 0
  stop : ∀ i, last < i → val i = 0

def liftW (p : Poly) : Table := p.map (C : ℝ →+* Poly)

def slice (z : ℝ) (p : Table) : Poly := p.map (evalRingHom z)

def letters (b : Block) : Table :=
  ∑ j ∈ range (b.last+1), C (C (b.val j) * X^(b.last-j)) * X^j

def lengths (A : ℕ → Poly) : List Block → Poly
  | [] => 1
  | b :: l => A b.last * lengths A l

def marks (B : Poly) (A : ℕ → Poly) : List Block → Table
  | [] => 0
  | b :: l => C B * liftW (A b.last) * marks B A l +
      C (lengths A l) * liftW B ^ l.length * letters b

def theta (r k : ℝ) := r + k*(1-r)

def denom (r k : ℝ) : Poly := 1 - C (theta r k) * X

def immortal (r k : ℝ) : Poly := C (1-k) * (1-C r*X)

def kernel (r k a s : ℝ) (d : ℕ) : Poly :=
  C a * denom r k + C ((1-s-a)*(1-r)*(1-k)) * X +
    C s * X^(d+1) * immortal r k

def contrast (p t g : ℝ) (purine : Bool) :=
  (if purine then 1-p else -p) * Real.exp (-g*t)

def normalizedLength (B : Poly) (A : ℕ → Poly) (z : ℝ) : List Block → ℝ
  | [] => 1
  | b :: l => (A b.last).eval z / B.eval z * normalizedLength B A z l

def normalizedMark (B : Poly) (A : ℕ → Poly) (z w : ℝ) : List Block → ℝ
  | [] => 0
  | b :: l => (A b.last).eval w / B.eval w * normalizedMark B A z w l +
      normalizedLength B A z l * (slice z (letters b)).eval w

def secant (x y : ℝ) := (Real.log (1-x) - Real.log (1-y))/(y-x)

def survives (k a : ℝ) := Real.exp (-(a * secant k a))

def leading (r k a : ℝ) (m : ℕ) := ((1-k)*r)^(m+1) * survives k a ^ m

def linear (u : ℝ) : Poly := 1 - C u * X

end FragmentRates
