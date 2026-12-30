module

public import MigrationCounts.Defs

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

variable {D : Type*} [Fintype D]

def potential (v : D → ℝ) (x : Counts D) : ℝ :=
  ∑ i, (x i : ℝ) * v i.1

def Dissipates (R : Rates D) (v : D → ℝ) (ρ : ℝ) :=
  0 < ρ ∧ (∀ d, 1 ≤ v d) ∧ ∀ i : Tag D,
    (R.reset i + R.reset (other i)) * v i.1 + ∑ d, R.jump i.1 d * (v i.1 - v d) ≥ ρ * v i.1

def Boundary (n : ℕ) (f : Payoff D) : Prop :=
  RangeAt n f ∧ ∀ x, size x = 0 → f x = 1

def rowGenerator [DecidableEq D] (R : Rates D) (x : Counts D) (i : Tag D) (f : Payoff D) :=
  proposals R x i f - rowRate R x i * f x

def generator [DecidableEq D] (R : Rates D) (f : Payoff D) (x : Counts D) :=
  ∑ i, (x i : ℝ) * rowGenerator R x i f

def Consistent [DecidableEq D] (n : ℕ) (f : Payoff D) : Prop :=
  ∀ x, size x < n → ∀ d, f (gain x (d,false)) + f (gain x (d,true)) = f x

def fair (x : Counts D) : ℝ := (1/2 : ℝ) ^ size x

end MigrationCounts
