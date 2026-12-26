module

public import Mathlib

@[expose] public section

open scoped BigOperators
open Classical

noncomputable section

namespace LikelihoodNJ

abbrev Dist (α : Type*) := α → α → ℝ
abbrev Weight (α : Type*) := α → α → α → α → ℝ

def contrast {α : Type*} (d : Dist α) : Weight α :=
  fun a b c e => (d a c + d a e + d b c + d b e)/2 - d a b - d c e

def affine {α : Type*} (d : Dist α) (s : ℝ) : Weight α :=
  fun a b c e => 1/3 + s * contrast d a b c e

def totalDist {α : Type*} (X : Finset α) (d : Dist α) : ℝ :=
  (∑ a ∈ X, ∑ b ∈ X, d a b)/2

def njScore {α : Type*} (X : Finset α) (d : Dist α) (a b : α) : ℝ :=
  ((X.card : ℝ)-2)*d a b - (∑ c ∈ X, d a c) - (∑ c ∈ X, d b c)

def quartScore {α : Type*} [DecidableEq α] (X : Finset α)
    (w : Weight α) (a b : α) : ℝ :=
  let R := (X.erase a).erase b
  (∑ c ∈ R, ∑ e ∈ R.erase c, w a b c e)/2

def meanMerge {α : Type*} (w : Weight α) (a b : α) : Weight (Option α) :=
  fun i j k l =>
    let z := fun x => w (i.getD x) (j.getD x) (k.getD x) (l.getD x)
    (z a + z b)/2

def reducedDist {α : Type*} (d : Dist α) (a b : α) : Dist (Option α)
  | some i, some j => d i j
  | none, some x => (d a x + d b x - d a b)/2
  | some x, none => (d a x + d b x - d a b)/2
  | none, none => 0

def fourDistinct {α : Type*} (i j k l : α) : Prop :=
  i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l

def avoidance {k : ℕ} (sizes : Fin k → ℕ) : ℕ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), sizes i * sizes j

def supportAgrees (target : Bool) (ε support : ℝ) : Prop :=
  if target then 1-ε ≤ support ∧ support ≤ 1 else 0 ≤ support ∧ support ≤ ε

abbrev Pattern := Fin 4 → Bool

def sign (b : Bool) : ℝ := if b then 1 else -1

def correlation (p : Pattern → ℝ) (i j : Fin 4) : ℝ :=
  ∑ x, p x * sign (x i) * sign (x j)

end LikelihoodNJ
