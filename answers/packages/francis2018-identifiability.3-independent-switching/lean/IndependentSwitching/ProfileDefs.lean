module

public import IndependentSwitching.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace IndependentSwitching

open Polynomial
variable {S T I : Type*} [Fintype S] [Fintype T]

def pathValue (d : S → ℕ) (x : ℝ) : ℝ :=
  uniformWeight S * ∑ s, x ^ d s

def pathPoly (d : S → ℕ) (r : ℕ) : Polynomial ℝ :=
  C (uniformWeight S) * ∑ s, X ^ (r * d s)

def matchPairs (F : I → S → ℕ) (G : I → T → ℕ) (x y : ℝ) : Prop :=
  0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ ∀ i, pathValue (F i) x = pathValue (G i) y

def calibrates (F : I → S → ℕ) (G : I → T → ℕ) : Prop :=
  ∀ x y : ℝ, 0 < x → x < 1 → 0 < y → y < 1 →
    (∀ i (f : ℝ → ℝ), uniformWeight S * ∑ s, f (x ^ F i s) =
      uniformWeight T * ∑ t, f (y ^ G i t)) → False

/-- Coefficient matrix for the unknown powers 1,y,…,y^(n−1). -/
def eliminationMatrix (a b n : ℕ) (d : S → ℕ) (e : T → ℕ) :
    Matrix (Fin n) (Fin n) (Polynomial ℝ) := fun i j =>
  if i.val < b then
    (if j = i then X^a else 0) -
      C (uniformWeight T) * ∑ t, (if j.val = i.val + e t then 1 else 0)
  else
    (if j = i then 1 else 0) -
      if j.val = i.val-b then pathPoly d 1 else 0

def powerVector (n : ℕ) (y : ℝ) : Fin n → ℝ := fun i => y ^ i.val

def evaluated {n : ℕ} (P : Matrix (Fin n) (Fin n) (Polynomial ℝ)) (x : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := (evalRingHom x).mapMatrix P

end IndependentSwitching
