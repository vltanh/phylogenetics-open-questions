module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Order.BigOperators.Group.List

/-! A binary CFN site on the four fringe trees incident to an NNI.
A node stores the probability on its incoming edge, so each edge occurs once.
Generating all Fitch outcomes is a finite definition of the site law. -/
@[expose] public noncomputable section
namespace Parsimony

inductive Fitch where
  | zero | one | both
deriving DecidableEq

def single (b : Bool) : Fitch := if b then .one else .zero

def combine : Fitch → Fitch → Fitch
  | .both, x => x
  | x, .both => x
  | x, y => if x = y then x else .both

def added (x y : Fitch) : ℤ := if x ≠ .both ∧ y ≠ .both ∧ x ≠ y then 1 else 0

def quartet (a b c d : Fitch) : ℤ :=
  added a b + added c d + added (combine a b) (combine c d)

inductive Fringe where
  | tip (p : ℝ)
  | fork (p : ℝ) (left right : Fringe)

def within (l h : ℝ) : Fringe → Prop
  | .tip p => l ≤ p ∧ p ≤ h
  | .fork p t u => l ≤ p ∧ p ≤ h ∧ within l h t ∧ within l h u

abbrev Law (α : Type) := List (α × ℝ)

def bindLaw {α β : Type} (xs : Law α) (f : α → Law β) : Law β :=
  xs.flatMap (fun row => (f row.1).map (fun y => (y.1, row.2 * y.2)))

def flip (p : ℝ) (b : Bool) : Law Bool := [(b,1-p),(!b,p)]

def outcome : Fringe → Bool → Law Fitch
  | .tip p, b => (flip p b).map (fun y => (single y.1, y.2))
  | .fork p t u, b => bindLaw (flip p b) (fun z =>
      bindLaw (outcome t z) (fun x => (outcome u z).map (fun y => (combine x y.1, y.2))))

def mass {α : Type} (xs : Law α) (f : α → Bool) : ℝ :=
  (xs.map (fun y => if f y.1 then y.2 else 0)).sum

def ambiguous (t : Fringe) : ℝ := mass (outcome t false) (fun x => decide (x = Fitch.both))
def wrong (t : Fringe) : ℝ := mass (outcome t false) (fun x => decide (x = Fitch.one))
def present (t : Fringe) : ℝ := 1 - ambiguous t
def bias (t : Fringe) : ℝ := 1 - 2 * wrong t / present t

structure EdgeView where
  q : ℝ
  a : Fringe
  b : Fringe
  c : Fringe
  d : Fringe

def bounded (v : EdgeView) (l h : ℝ) : Prop :=
  l ≤ v.q ∧ v.q ≤ h ∧ within l h v.a ∧ within l h v.b ∧ within l h v.c ∧ within l h v.d

def site (v : EdgeView) : Law ℤ :=
  bindLaw (flip v.q false) (fun r => bindLaw (outcome v.a false) (fun a =>
    bindLaw (outcome v.b false) (fun b => bindLaw (outcome v.c r) (fun c =>
      (outcome v.d r).map (fun d => (quartet a c b d.1 - quartet a b c d.1, d.2))))))

def meanGap (v : EdgeView) : ℝ := ((site v).map (fun y => (y.1 : ℝ) * y.2)).sum

def alignment (v : EdgeView) : ℕ → Law ℤ
  | 0 => [(0,1)]
  | m+1 => bindLaw (alignment v m) (fun s => (site v).map (fun y => (s+y.1,y.2)))

def bad (v : EdgeView) (m : ℕ) : ℝ :=
  mass (alignment v m) (fun s => decide (s ≤ 0))

def rowBounded (v : EdgeView) : Prop :=
  bounded v (4/1000) (20/1000) ∨ bounded v (20/1000) (50/1000) ∨
  bounded v (50/1000) (75/1000) ∨ bounded v (75/1000) (91/1000)

def Region (p : ℝ) := ∃ x : ℝ, 0 < x ∧ x < 1 ∧
  (1-2*p)*(4-2*x^2) = 3-x^2 ∧ (1-2*p)^2 ≤ 2*x-x^2

def perfect (p : ℝ) : ℕ → Fringe
  | 0 => .tip p
  | n+1 => .fork p (perfect p n) (perfect p n)

def witness (p : ℝ) (n : ℕ) : EdgeView :=
  ⟨p,.tip p,perfect p n,.tip p,perfect p n⟩

end Parsimony

namespace ParsimonyChallenge
open Parsimony

/-- Lemma 1. An actual score difference has this expression in the conditional singleton biases. -/
theorem localFormula (v : EdgeView) (hv : bounded v 0 (1/2))
    (hs : 0 < present v.a ∧ 0 < present v.b ∧ 0 < present v.c ∧ 0 < present v.d) :
    meanGap v = present v.a * present v.b * present v.c * present v.d / 4 *
      (bias v.a * bias v.b + bias v.c * bias v.d -
      (1 - 2*v.q) * (bias v.a * bias v.c + bias v.b * bias v.d)) := by
  sorry

/-- Theorem 2. Expectation and the per-neighbour finite-sample guarantee, before taking the union bound. -/
theorem shortEdges (v : EdgeView) (u P : ℝ) (hu : 0 < u) (hv : bounded v u P)
    (hP : P ≤ 1/64) (hP2 : P^2 ≤ u/16) (m : ℕ) :
    v.q/2 ≤ meanGap v ∧ bad v m ≤ Real.exp (-(m : ℝ)*v.q/8) := by
  sorry

/-- Theorem 3. A uniform NNI gap and tail throughout each rate interval in the table. -/
theorem rowGap (v : EdgeView) (hv : rowBounded v) (m : ℕ) :
    1/500 < meanGap v ∧ bad v m ≤ Real.exp (-(m : ℝ)/(2*500^2)) := by
  sorry

/-- Theorem 4. Equal positive expected edge lengths through one tenth. -/
theorem lengthTenth (v : EdgeView) (t : ℝ) (ht : 0 < t) (hsmall : t ≤ 1/10)
    (hv : bounded v ((1-Real.exp (-2*t))/2) ((1-Real.exp (-2*t))/2)) :
    0 < meanGap v := by
  sorry

theorem sharp (p : ℝ) (hp : 0 < p) (hp' : p < 1/2) :
    (Region p ∧ ∀ v, bounded v p p → 0 < meanGap v) ∨
    (¬ Region p ∧ ∃ n, meanGap (witness p n) < 0) := by
  sorry

theorem threshold : ∃ p₀ : ℝ, 116412549225/10^12 < p₀ ∧ p₀ < 116412549226/10^12 ∧
    (∀ p : ℝ, 0 < p → p ≤ p₀ → ∀ v, bounded v p p → 0 < meanGap v) ∧
    (∀ p : ℝ, 0 < p → p < p₀ → ∃ μ : ℝ, 0 < μ ∧ ∀ v, bounded v p p →
      μ ≤ meanGap v ∧ ∀ m, bad v m ≤ Real.exp (-(m : ℝ)*(μ^2/2))) ∧
    (∀ p : ℝ, p₀ < p → p < 1/2 → ∃ n, meanGap (witness p n) < 0) := by
  sorry

end ParsimonyChallenge
