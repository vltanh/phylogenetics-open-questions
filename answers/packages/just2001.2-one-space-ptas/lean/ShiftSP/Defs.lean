module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
@[expose] public noncomputable section
namespace ShiftSP
open Finset
open scoped Classical

variable {I J X : Type}

def draw (T : I → J → ℝ) : List I → J → ℝ
  | [], _ => 0
  | i::l, k => T i k + draw T l k

def est [Fintype I] (T : I → J → ℝ) (l : List I) (k : J) :=
  (Fintype.card I : ℝ) * draw T l k / l.length

def sq [Fintype J] (v : J → ℝ) := ∑ k, (v k)^2

structure Code (X J : Type) where
  cost : X → X → ℝ
  read : X → J → ℝ
  change : X → X → J → ℝ

variable [Fintype J]

def rad (D : Code X J) (x a : X) := sq (fun k => D.read x k - D.read a k)

structure Valid (D : Code X J) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  price : ∀ x a, rad D x a ≤ 4*D.cost x a
  energy : ∀ a y, sq (D.change a y) ≤ K*rad D y a
  rep : ∀ x a y, ∑ k, D.read x k * D.change a y k = D.cost x y - D.cost x a

variable [Fintype I] [LinearOrder I] (D : Code X J)

def past (x : I → X) (i : I) (u : X) :=
  ∑ j, if j < i then D.cost (x j) u else 0

def future (y : I → X) (i : I) (u : X) :=
  ∑ j, if i < j then D.cost u (y j) else 0

def score (x : I → X) := ∑ i, future D x i (x i)

def field (a : X) (y : I → X) (j : I) (z : I × J) :=
  if z.1 < j then D.change a (y j) z.2 else 0

def predict (a : X) (Z : I × J → ℝ) (i : I) (u : X) :=
  future D (fun _ => a) i u + ∑ k, D.read u k * Z (i,k)

def localCost (a : X) (Z : I × J → ℝ) (r : ℝ) (x : I → X) (i : I) (u : X) :=
  past D x i u + predict D a Z i u + r*rad D u a

def vector {C A : Type} [Fintype C] (d : C → A → A → ℝ) : Code (C → A) (C × A) where
  cost x y := ∑ c, d c (x c) (y c)
  read x z := if x z.1 = z.2 then 1 else 0
  change a y z := d z.1 z.2 (y z.1) - d z.1 z.2 (a z.1)

end ShiftSP
