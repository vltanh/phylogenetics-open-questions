import Mathlib

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace GsrSynteny

abbrev Coeff (n : Nat) := Fin n → Fin n → ℝ
abbrev MarkVec (n : Nat) := Fin n → ℝ

def dot {n : Nat} (a b : MarkVec n) : ℝ := ∑ i, a i * b i

def multiply {n : Nat} (A B : Coeff n) : Coeff n :=
  fun i j => ∑ k, A i k * B k j

def identity (n : Nat) : Coeff n := fun i j => if i = j then 1 else 0

def redraw {n : Nat} (pi : MarkVec n) : Coeff n := fun _ j => pi j

def rowStochastic {n : Nat} (A : Coeff n) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j = 1

def normalized {n : Nat} (pi : MarkVec n) : Prop :=
  (∀ i, 0 ≤ pi i) ∧ ∑ i, pi i = 1

def markedKernel {n : Nat} (P : Coeff n) (pi : MarkVec n) (h : ℝ) : Coeff n :=
  fun i j => Real.exp (-h) * P i j + (1 - Real.exp (-h)) * pi j

def scalarPropagator (birth death : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(birth + death) * t + 2 * h t)

def closedPropagator {n : Nat} (birth death : ℝ) (h : ℝ → ℝ)
    (P : ℝ → Coeff n) (pi : MarkVec n) (t : ℝ) : Coeff n :=
  fun i j => scalarPropagator birth death h t * markedKernel (P t) pi (h t) i j

def coefficient {n : Nat} (Q : Coeff n) (pi : MarkVec n)
    (birth death extinct : ℝ) : Coeff n :=
  fun i j => Q i j - (birth + death) * identity n i j +
    birth * extinct * (identity n i j + redraw pi i j)

def InversionPropagator {n : Nat} (Q : Coeff n) (P : ℝ → Coeff n) : Prop :=
  P 0 = identity n ∧ ∀ t, 0 ≤ t → ∀ i j,
    HasDerivAt (fun u => P u i j) (multiply Q (P t) i j) t

def MarkedODE {n : Nat} (Q : Coeff n) (pi : MarkVec n) (birth death : ℝ)
    (extinction : ℝ → ℝ) (F : ℝ → Coeff n) : Prop :=
  F 0 = identity n ∧ ∀ t, 0 ≤ t → ∀ i j,
    HasDerivAt (fun u => F u i j)
      (multiply (coefficient Q pi birth death (extinction t)) (F t) i j) t

def duplication {n : Nat} (pi : MarkVec n) (parent left right : Fin n) : ℝ :=
  ((if left = parent then pi right else 0) +
    (if right = parent then pi left else 0)) / 2

/-- A finite reconciliation recurrence with its original placement weights. -/
inductive Grid (n : Nat) where
  | tip (emission : MarkVec n)
  | transfer (weight : ℝ) (kernel : Coeff n) (child : Grid n)
  | split (weight : ℝ) (left right : Grid n)
  | duplicate (weight : ℝ) (left right : Grid n)
  | alternative (left right : Grid n)

def eval {n : Nat} (pi : MarkVec n) : Grid n → MarkVec n
  | .tip g => g
  | .transfer w K child => fun a => w * dot (K a) (eval pi child)
  | .split w left right => fun a => w * (eval pi left a * eval pi right a)
  | .duplicate w left right => fun a =>
      w * ((eval pi left a * dot pi (eval pi right) +
        eval pi right a * dot pi (eval pi left)) / 2)
  | .alternative left right => fun a => eval pi left a + eval pi right a

def scalarEval {n : Nat} : Grid n → ℝ
  | .tip _ => 1
  | .transfer w _ child => w * scalarEval child
  | .split w left right => w * (scalarEval left * scalarEval right)
  | .duplicate w left right => w * (scalarEval left * scalarEval right)
  | .alternative left right => scalarEval left + scalarEval right

def Unobserved {n : Nat} : Grid n → Prop
  | .tip g => ∀ a, g a = 1
  | .transfer _ K child => rowStochastic K ∧ Unobserved child
  | .split _ left right => Unobserved left ∧ Unobserved right
  | .duplicate _ left right => Unobserved left ∧ Unobserved right
  | .alternative left right => Unobserved left ∧ Unobserved right

def sumOverMarks {n : Nat} (pi : MarkVec n) : Grid n → MarkVec n
  | .tip g => g
  | .transfer w K child => fun a => ∑ b, w * K a b * sumOverMarks pi child b
  | .split w left right => fun a =>
      w * sumOverMarks pi left a * sumOverMarks pi right a
  | .duplicate w left right => fun a => ∑ b, ∑ c,
      w * duplication pi a b c * sumOverMarks pi left b * sumOverMarks pi right c
  | .alternative left right => fun a => sumOverMarks pi left a + sumOverMarks pi right a

def tv {n : Nat} (a b : MarkVec n) : ℝ := (∑ i, |a i - b i|) / 2

end GsrSynteny
