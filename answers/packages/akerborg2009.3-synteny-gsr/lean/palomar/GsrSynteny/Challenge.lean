import Mathlib

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace GsrSyntenyChallenge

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


theorem reset_commutes {n : Nat} (Q : Coeff n) (pi : MarkVec n)
    (rows : ∀ i, ∑ j, Q i j = 0) (stationary : ∀ j, ∑ i, pi i * Q i j = 0) :
    multiply Q (redraw pi) = 0 ∧ multiply (redraw pi) Q = 0 := by
  sorry

theorem marked_kernel_normalized {n : Nat} (P : Coeff n) (pi : MarkVec n)
    (h : ℝ) (nonneg : 0 ≤ h) (p : rowStochastic P) (background : normalized pi) :
    rowStochastic (markedKernel P pi h) := by
  sorry

theorem closed_form_solves_marked_ode {n : Nat} (Q : Coeff n) (P : ℝ → Coeff n)
    (pi : MarkVec n) (birth death : ℝ) (extinction h : ℝ → ℝ)
    (rows : ∀ i, ∑ j, Q i j = 0)
    (background : normalized pi)
    (stationary : ∀ j, ∑ i, pi i * Q i j = 0)
    (propagator : InversionPropagator Q P)
    (h_zero : h 0 = 0)
    (h_deriv : ∀ t, 0 ≤ t → HasDerivAt h (birth * extinction t) t) :
    MarkedODE Q pi birth death extinction (closedPropagator birth death h P pi) := by
  sorry

theorem marked_row_sums {n : Nat} (P : ℝ → Coeff n) (pi : MarkVec n)
    (birth death : ℝ) (h : ℝ → ℝ) (t : ℝ)
    (stochastic : rowStochastic (P t)) (background : normalized pi) :
    ∀ i, ∑ j, closedPropagator birth death h P pi t i j = scalarPropagator birth death h t := by
  sorry

theorem edge_total_variation {n : Nat} (P : Coeff n) (pi : MarkVec n)
    (h : ℝ) (h_nonneg : 0 ≤ h) (i : Fin n) :
    tv (markedKernel P pi h i) (P i) = (1 - Real.exp (-h)) * tv (P i) pi := by
  sorry

theorem duplicate_normalized {n : Nat} (pi : MarkVec n) (p : normalized pi) (a : Fin n) :
    (∀ b c, 0 ≤ duplication pi a b c) ∧ ∑ b, ∑ c, duplication pi a b c = 1 := by
  sorry

theorem upgraded_grid_sum {n : Nat} (pi : MarkVec n) (grid : Grid n) :
    eval pi grid = sumOverMarks pi grid := by
  sorry

theorem original_grid_marginal {n : Nat} (pi founder : MarkVec n) (grid : Grid n)
    (background : normalized pi) (root : normalized founder) (missing : Unobserved grid) :
    dot founder (eval pi grid) = scalarEval grid := by
  sorry

end GsrSyntenyChallenge
