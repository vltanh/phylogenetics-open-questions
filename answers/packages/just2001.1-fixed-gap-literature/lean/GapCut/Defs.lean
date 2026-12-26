module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public noncomputable section
namespace GapCut
open Finset
open scoped Classical

variable {A V E : Type}

def eqv (a b : A) : ℝ := if a = b then 1 else 0

variable [Fintype V] (x y : V → A)

def rows (f : A → ℝ) := ∑ i, (f (x i) + f (y i))

def collide := ∑ i, eqv (x i) (y i)

def size (a : A) := rows x y (eqv a)

def spread := rows x y (fun a => (Fintype.card V : ℝ) - size x y a + collide x y)

def gap (g : ℝ) :=
  g * rows x y (fun a => rows x y (fun b => 1 - eqv a b))

def side (x : V → A) (a : A) (i : V) := decide (a = x i)

variable [Fintype E] (u v : E → V)

def uncut (z : V → A) := ∑ e, eqv (z (u e)) (z (v e))

def cubic := ∀ f : V → ℝ, ∑ e, (f (u e) + f (v e)) = 3 * ∑ i, f i

def lower (x y : V → A) (g B : ℝ) :=
  gap x y g + (2*g*(Fintype.card V : ℝ))*collide x y + B*uncut u v x

def bench (z : V → Bool) (g B : ℝ) :=
  2*g*(Fintype.card V : ℝ)^2 + B*uncut u v z

def charged (h : ℕ → ℝ) (r : List ℕ) := (r.map h).sum

def covers (L : Finset ℕ) (R : Finset ℕ) (r : List ℕ) : Prop :=
  (∀ i ∈ r, 0 < i) ∧ r.sum = (L \ R).card

def marker (d i : ℕ) := (d+1)*i

end GapCut
