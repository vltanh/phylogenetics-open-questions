module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
@[expose] public noncomputable section
namespace MetricPieces
open Finset

variable {X : Type}

structure Distance (X : Type) where
  d : X → X → ℝ
  diag : ∀ x, d x x = 0
  sym : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  pos : ∀ x y, x ≠ y → 0 < d x y

structure TreeOn (s : Finset X) (a : X → X → ℝ) : Prop where
  diag : ∀ x ∈ s, a x x = 0
  sym : ∀ x ∈ s, ∀ y ∈ s, a x y = a y x
  four : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, ∀ w ∈ s,
    a x y + a z w ≤ max (a x z + a y w) (a x w + a y z)

def Fits (m : Distance X) (s : Finset X) (L : ℝ) :=
  ∃ a, TreeOn s a ∧ ∀ x ∈ s, ∀ y ∈ s, m.d x y ≤ a x y ∧ a x y ≤ L * m.d x y

def Diameter (m : Distance X) (s : Finset X) (D : ℝ) :=
  (∃ x ∈ s, ∃ y ∈ s, m.d x y = D) ∧ ∀ x ∈ s, ∀ y ∈ s, m.d x y ≤ D

def Approx (m : Distance X) (s : Finset X) (β : ℝ) :=
  ∀ t ⊆ s, ∀ D, (∀ x ∈ t, ∀ y ∈ t, m.d x y ≤ D) → 0 ≤ D →
    ∃ a, TreeOn t a ∧ ∀ x ∈ t, ∀ y ∈ t, m.d x y ≤ a x y ∧ a x y ≤ m.d x y + β * D

def Separated (m : Distance X) (t : Finset X) (δ : ℝ) :=
  ∀ x ∈ t, ∀ y ∈ t, x ≠ y → δ ≤ m.d x y

structure Projection (s t : Finset X) (f : X → X) : Prop where
  sub : t ⊆ s
  maps : ∀ x ∈ s, f x ∈ t
  fix : ∀ x ∈ t, f x = x

structure Cover (m : Distance X) (s t : Finset X) (f : X → X) (r : ℝ) : Prop
    extends Projection s t f where
  inside : ∀ x ∈ s, ∀ y ∈ s, f x = f y → m.d x y < r
  outside : ∀ x ∈ s, ∀ y ∈ s, f x ≠ f y → m.d x (f x) + m.d y (f y) < r

def Packing (m : Distance X) (s : Finset X) (δ R : ℝ) :=
  ∃ t : Finset X, ∃ f : X → X, ∃ r : ℝ, Projection s t f ∧ 2 ≤ t.card ∧
    0 ≤ r ∧ Separated m t δ ∧ Separated m t (R*r) ∧
    ∀ x ∈ s, ∀ y ∈ s, f x ≠ f y → m.d x (f x) + m.d y (f y) ≤ r

def fibre [DecidableEq X] (s : Finset X) (f : X → X) (i : X) :=
  s.filter fun x => f x = i

def join [DecidableEq X] (f : X → X) (u : X → X → ℝ) (a : X → X → X → ℝ)
    (x y : X) :=
  if f x = f y then a (f x) x y
  else a (f x) x (f x) + u (f x) (f y) + a (f y) y (f y)

end MetricPieces
