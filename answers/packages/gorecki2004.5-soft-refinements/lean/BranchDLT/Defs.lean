module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Fintype.Basic
@[expose] public noncomputable section
namespace BranchDLT
open Finset
open scoped Classical

variable {I P : Type*}

def unitAt (a b : P) : ℤ := if a = b then 1 else 0

def arc (d : P → ℤ) := ∃ a b, ∀ p, d p = unitAt a p - unitAt b p

def sign (x : ℤ) := x = 1 ∨ x = -1

def load [Fintype I] (f : I → P) (p : P) := ∑ i, unitAt (f i) p

def capacity [Fintype I] (stay : P) (m : ℤ) (f : I → P) :=
  ∀ p, p ≠ stay → load f p ≤ m

def works [Fintype I] (ok : I → P → Prop) (stay : P) (m : ℤ) (f : I → P) :=
  (∀ i, ok i (f i)) ∧ capacity stay m f

def total [Fintype I] (w : I → P → ℤ) (a b m : ℤ) (f : I → P) :=
  a*m + b + ∑ i, w i (f i)

def optimum [Fintype I] (ok : I → P → Prop) (w : I → P → ℤ) (a b : ℤ)
    (stay : P) (m v : ℤ) :=
  (∃ f, works ok stay m f ∧ total w a b m f = v) ∧
  ∀ f, works ok stay m f → v ≤ total w a b m f

def exactLCA [Fintype I] (stay : P) (f : I → P) :=
  (∃ i, f i = stay) ∨ (∃ i j, f i ≠ f j)

def packing [Fintype I] (stay : P) (m : ℕ) (f : I → P) :=
  ∃ row : I → ℕ, (∀ i, f i ≠ stay → row i < m) ∧
    ∀ i j, f i = f j → f i ≠ stay → row i = row j → i = j

def ordinary (D L d k r m : ℤ) :=
  D*(r+m-1) + L*(d*m-(k-r))

def donor (D L T r m v h : ℤ) :=
  D*(r+m-1) + L*(m-v) + T*h

def best (s : Set ℤ) (x : ℤ) := x ∈ s ∧ ∀ y ∈ s, x ≤ y

def assemble [Fintype I] (rule : P → Prop) (fee : P → ℤ)
    (A : P → I → Set ℤ) : Set ℤ :=
  {x | ∃ p, rule p ∧ ∃ f : I → ℤ, (∀ i, f i ∈ A p i) ∧ fee p + ∑ i, f i = x}

end BranchDLT
