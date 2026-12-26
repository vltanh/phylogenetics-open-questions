module
public import Mathlib
@[expose] public noncomputable section
namespace RandomCFN
open Finset
open scoped Classical

def pair (t p q : ℝ) : ℝ := (p-t)^2 + (q-t)^2

def env (t v : ℝ) : ℝ := t^2 - 2*v^2 + (max (2*v-t) 0)^2

def relax (x y z D v w : ℝ) : ℝ :=
  env x v + env y w + env z w + (v^2-D)^2

def symLoss (x y z D v w : ℝ) : ℝ :=
  2*(v-x)^2 + 2*(w-y)^2 + 2*(w-z)^2 + (v^2-D)^2

def full (x y z D a b c d e : ℝ) : ℝ :=
  pair x (a*b) (c*d) + pair y (a*c*e) (b*d*e) +
    pair z (a*d*e) (b*c*e) + (a*b*c*d-D)^2

def unit (a : ℝ) : Prop := 0 ≤ a ∧ a ≤ 1

structure Phase (x y z D r : ℝ) : Prop where
  yz : 0 < z
  order : z ≤ y
  top : y ≤ x
  range : 0 < r ∧ r < 1
  gap : (y+z)/2 < r
  moment : 0 ≤ D ∧ D ≤ r^2
  cubic : x = r * (1 + r^2-D)

def minLoss (x y z D r : ℝ) := symLoss x y z D r ((y+z)/2)

def evalQ (p : Fin 3 → ℝ) (w : ℝ) := p 0 + p 1*w + p 2*w^2

def eliminant (p q : Fin 3 → ℝ) :=
  (p 2*q 0 - q 2*p 0)^2 - (p 2*q 1 - q 2*p 1)*(p 1*q 0 - q 1*p 0)

def radial (z : ℝ) := 1 - 2*z / (1+z^2)

end RandomCFN
