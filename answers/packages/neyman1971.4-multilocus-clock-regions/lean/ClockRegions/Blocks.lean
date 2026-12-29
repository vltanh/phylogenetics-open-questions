module
public import ClockRegions.Experiment
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ClockRegions
open Finset Filter Topology
open scoped Classical

variable {n : ℕ}

structure Term where
  a : ℝ
  b : ℝ
  c : ℝ

def term (u : Term) (x y : ℝ) := u.a + u.b*x + u.c*y

def block (l : List Term) (x y : ℝ) := (l.map fun u => term u x y).prod

def moment (w x y : Fin n → ℝ) (i j : ℕ) := ∑ k, w k * x k ^ i * y k ^ j

def nodes (r h : ℝ) (k : Fin n) := Real.exp (-(r + k.val*h))

def sisters (r h t : ℝ) (k : Fin n) := Real.exp (-(r + k.val*h)*t)

def degree (i j : Fin n → ℕ) (t : ℝ) (k : Fin n) := (i k : ℝ) + j k * t

def basis (i j : Fin n → ℕ) (h t : ℝ) :=
  Matrix.vandermonde (fun k => Real.exp (-h * degree i j t k))

end ClockRegions
