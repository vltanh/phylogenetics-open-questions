module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
@[expose] public noncomputable section
namespace FragmentLaw
open Finset Real
open scoped Classical Matrix

def geom (r : ℝ) (k : ℕ) := (1-r)*r^k

def wordMass (ρ r : ℝ) (n : ℕ) := (1-ρ)*ρ*(1-r)*(r+ρ*(1-r))^n

def cuts (ρ r : ℝ) := ρ*(1-r)/(r+ρ*(1-r))

variable {S : Type}

def balanced (π : S → ℝ) (K : Matrix S S ℝ) :=
  ∀ x y, π x*K x y = π y*K y x

def invariant (R : S → S) (K : Matrix S S ℝ) :=
  ∀ x y, K (R x) (R y) = K x y

def parity (x : ℝ) := (1-exp (-2*x))/2

def flip (R : S → S) (p : ℝ) (K : Matrix S S ℝ) : Matrix S S ℝ :=
  Matrix.of fun x y => (1-p)*K x y + p*K x (R y)

def joint {C : Type} [Fintype C] (w : C → ℝ) (π : S → ℝ)
    (K : C → Matrix S S ℝ) : Matrix S S ℝ :=
  Matrix.of fun x y => ∑ c, w c * (π x * K c x y)

def increasing (r : S → ℕ) (X : Matrix S S ℝ) :=
  ∀ x y, X x y ≠ 0 → r x < r y

def path [Fintype S] [DecidableEq S] (X : Matrix S S ℝ) (n : ℕ) :=
  ∑ k ∈ range n, X ^ k

def kernel (u b w : ℝ) (X Y Z : Matrix S S ℝ) [Fintype S] :=
  u • X + u • Y + b • Z + (w-u^2) • (X*Y)

end FragmentLaw
