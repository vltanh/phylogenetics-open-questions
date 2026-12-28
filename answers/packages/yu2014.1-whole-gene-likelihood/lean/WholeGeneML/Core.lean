module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

set_option autoImplicit false

@[expose] public section

namespace WholeGeneML
noncomputable section
open Finset
open scoped Classical

inductive Circuit (P : Type) where
  | num (k : ℕ)
  | plus (a b : Circuit P)
  | times (a b : Circuit P)
  | div (a : Circuit P) (d : ℕ)
  | draw (i : P) (a b : Circuit P)

variable {P : Type}

def Circuit.value (x : P → ℝ) : Circuit P → ℝ
  | .num k => k
  | .plus a b => a.value x + b.value x
  | .times a b => a.value x * b.value x
  | .div a d => a.value x / d
  | .draw i a b => x i * a.value x + (1-x i) * b.value x

def Circuit.depth : Circuit P → ℕ
  | .num _ => 0
  | .plus a b => max a.depth b.depth
  | .times a b => a.depth + b.depth
  | .div a _ => a.depth
  | .draw _ a b => max a.depth b.depth + 1

def addAll : List (Circuit P) → Circuit P
  | [] => .num 0
  | a::s => .plus a (addAll s)

def multiply : List (Circuit P) → Circuit P
  | [] => .num 1
  | a::s => .times a (multiply s)

def cube (x : P → ℝ) := ∀ i, x i ∈ Set.Icc (0:ℝ) 1

def interior (x : P → ℝ) := ∀ i, x i ∈ Set.Ioo (0:ℝ) 1

def tracks (ρ : ℝ) (x y : P → ℝ) :=
  ∀ i, ρ*x i ≤ y i ∧ ρ*(1-x i) ≤ 1-y i

def mix : ℕ → (ℕ → ℝ) → ℝ → ℝ → ℝ
  | 0, b, _, _ => b 0
  | d+1, b, a, z => a * mix d b a z + z * mix d (fun j => b (j+1)) a z

abbrev Curve (P : Type) := ℕ → Circuit P

def draw (i : P) : ℕ → Curve P → Circuit P
  | 0, c => c 0
  | d+1, c => .draw i (draw i d (fun j => c (j+1))) (draw i d c)

def liftOnce (d : ℕ) (c : Curve P) : Curve P := fun j =>
  .div (.plus (.times (.num (d+1-j)) (c j)) (.times (.num j) (c (j-1)))) (d+1)

def liftMany : ℕ → ℕ → Curve P → Curve P
  | 0, _, c => c
  | k+1, d, c => liftOnce (d+k) (liftMany k d c)

def atPoint (x : P → ℝ) (d : ℕ) (c : Curve P) (z : ℝ) :=
  mix d (fun j => (c j).value x) (1-z) z

end
end WholeGeneML
