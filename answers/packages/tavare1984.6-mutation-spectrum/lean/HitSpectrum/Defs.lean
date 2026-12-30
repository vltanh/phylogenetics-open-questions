module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
@[expose] public noncomputable section
namespace HitSpectrum
open Finset Real
open scoped Classical Matrix

def psi (x : ℝ) := x-log (1+x)
def agreeProb {J : Type} [Fintype J] (x : J → ℝ) :=
  ∏ j, (1+x j)*exp (-x j)

def hidden (k : ℕ) := k-1

variable {S I : Type} [Fintype I]

def penalty (a : S → I → ℝ) (z : I → ℝ) (rate : ℝ) (s : S) :=
  rate * ∑ i, a s i * (1-z i)

def operator [DecidableEq S] (Q : Matrix S S ℝ) (exit fee : S → ℝ) :=
  Matrix.diagonal (fun s => exit s + fee s) - Q

def descend [Fintype S] (Q : Matrix S S ℝ) (exit fee root : S → ℝ) :
    ℕ → S → ℝ
  | 0 => fun _ => 0
  | n+1 => fun i => (root i + ∑ j, Q i j * descend Q exit fee root n j) / (exit i + fee i)

end HitSpectrum
