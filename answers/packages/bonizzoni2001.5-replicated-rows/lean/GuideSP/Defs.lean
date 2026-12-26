module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public noncomputable section
namespace GuideSP
open Finset
open scoped Classical

structure Law {I : Type} [Fintype I] (p : I → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  mass : ∑ i, p i = 1

structure Dist {A : Type} (d : A → A → ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ d a b
  refl : ∀ a, d a a = 0
  sym : ∀ a b, d a b = d b a
  via : ∀ a b c, d a b ≤ d c a + d c b

variable {I : Type} [Fintype I]
def avg (p f : I → ℝ) := ∑ i, p i * f i
def pairs (p : I → ℝ) (d : I → I → ℝ) := avg p (fun i => avg p (d i))
def massSq (p : I → ℝ) := ∑ i, p i ^ 2
def correction (p : I → ℝ) (d : I → I → ℝ) :=
  pairs p (fun i j => p i * p j * d i j)
def star (p : I → ℝ) (d : I → I → ℝ) (i : I) :=
  2 * avg p (fun j => (1-p j) * d i j)

variable {A : Type}
def hist (p : I → ℝ) (x : I → A) (a : A) :=
  ∑ i, if x i = a then p i else 0

def col (p : I → ℝ) (d : A → A → ℝ) (x : I → A) :=
  pairs p (fun i j => d (x i) (x j))

def reach (p : I → ℝ) (d : A → A → ℝ) (x : I → A) (u : A) :=
  avg p (fun i => d u (x i))

def saving (p : I → ℝ) (d : A → A → ℝ) (x : I → A) (u : A) :=
  ∑ i, p i * (hist p x (x i) * d u (x i))

structure Script (K A : Type) where
  symbol : K → A
  insert : Option K → List A

def discrepancy {K : Type} [Fintype K] (d : A → A → ℝ) (e : List A → List A → ℝ)
    (x y : Script K A) :=
  (∑ i, d (x.symbol i) (y.symbol i)) + ∑ j, e (x.insert j) (y.insert j)

def gain (γ : ℝ) (d r s E : ℝ) := max 0 (γ*d+r+s-E)
def stable (γ : ℝ) (d a : ℝ) := max 0 (γ*d-a)

end GuideSP
