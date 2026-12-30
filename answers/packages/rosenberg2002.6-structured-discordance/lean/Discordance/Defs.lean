module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr

@[expose] public section

noncomputable section
open scoped BigOperators

namespace Discordance

def probLaw {T : Type*} [Fintype T] (p : T → ℝ) : Prop :=
  (∀ t, 0 ≤ p t) ∧ ∑ t, p t = 1

def mandatory {T : Type*} (R γ : ℝ) (a b : T → ℝ) (t : T) : ℝ :=
  (1 - R) * ((1 - γ) * a t + γ * b t)

def positiveExcess {T : Type*} [Fintype T] (k p : T → ℝ) : ℝ :=
  ∑ t, max 0 (k t - p t)

def mismatch {T : Type*} [Fintype T] [DecidableEq T]
    (x : T → T → ℝ) : ℝ :=
  ∑ t, ∑ y, if t = y then 0 else x t y

def coupling {T : Type*} [Fintype T] (x : T → T → ℝ)
    (q p : T → ℝ) : Prop :=
  (∀ t y, 0 ≤ x t y) ∧
    (∀ t, ∑ y, x t y = q t) ∧ (∀ y, ∑ t, x t y = p y)

def observedTruth {T : Type*} (ρ γ : ℝ) (a b c : T → ℝ) (t : T) : ℝ :=
  mandatory ρ γ a b t + ρ * c t

def exposed (A B C ρ z z₀ : ℝ) (j : ℕ) : ℝ :=
  (1 - ρ) * ((z₀ * z ^ j) * A + (1 - z₀ * z ^ j) * B) + ρ * C

end Discordance
