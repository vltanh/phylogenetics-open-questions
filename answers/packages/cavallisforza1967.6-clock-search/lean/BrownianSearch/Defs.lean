module
public import Mathlib
@[expose] public noncomputable section
namespace BrownianSearch
open Finset
open scoped Classical

structure State where
  tips : ℝ
  near : ℝ
  eff : ℝ
  piv : List ℝ
  edges : List ℝ

def merge (a b : ℝ) (A B : State) : State where
  tips := A.tips + B.tips
  near := min (a + A.near) (b + B.near)
  eff := (a + A.eff) * (b + B.eff) / (a + A.eff + (b + B.eff))
  piv := (a + A.eff + (b + B.eff)) :: A.piv ++ B.piv
  edges := a :: b :: A.edges ++ B.edges

inductive Separated (h : ℝ) : State → Prop
  | tip : Separated h ⟨1, 0, 0, [], []⟩
  | node {A B : State} (a b : ℝ) (l : Separated h A) (r : Separated h B)
      (ha : 0 ≤ a) (hb : 0 ≤ b) (pair : h ≤ (a + A.near) + (b + B.near)) :
      Separated h (merge a b A B)

def objective (p D Q : ℝ) : ℝ := p * Real.log D + Q

def unitCost (p : ℝ) (d : ℕ) (D Q t : ℝ) : ℝ :=
  objective p (t ^ d * D) (Q / t)

def faceEquation (p D M N D' M' N' : ℝ) :=
  p * D' * M ^ 2 + D * (N' * M - N * M')

def shape (k x : ℝ) :=
  (1 + 2*x) * (1 + x + k)^3 * (1 + x) / (3 + 4*x)^3

def level (x : ℝ) := 2 + 2*x^2*(8*x+9)/(8*x^2+12*x+3)

def ShapeMin (k x : ℝ) : Prop := 0 ≤ x ∧ ∀ y, 0 ≤ y → shape k x ≤ shape k y

def feasible (a u : ℝ) : Prop := a = 0 → u = 0

end BrownianSearch
