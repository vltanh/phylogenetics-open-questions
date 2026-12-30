module

public import RTDMosaic.TileDefs

@[expose] public section

noncomputable section
open Finset

namespace RTDMosaic

variable {A : Type*} [DecidableEq A]

def charge (a b : A) : ℕ := if a = b then 0 else 1

/-- Every completed run has length at least r. The current run has length at least t. -/
def Runs (n r t : ℕ) (z : ℕ → A) : Prop :=
  t ≤ n+1 ∧ (∀ b ∈ switches n z, r ≤ b ∧ b+t ≤ n+1) ∧
  ∀ b ∈ switches n z, ∀ d ∈ switches n z, b < d → b+r ≤ d

/-- Reachability with an error budget e and exactly j jumps. -/
def reach (x : ℕ → A) (r : ℕ) : ℕ → ℕ → ℕ → ℕ → A → Prop
  | 0, e, j, t, a => charge (x 0) a ≤ e ∧ j = 0 ∧ t ≤ 1
  | n+1, e, j, t, a =>
    let w := charge (x (n+1)) a
    w ≤ e ∧ (reach x r n (e-w) j (t-1) a ∨
      (0 < j ∧ t ≤ 1 ∧ ∃ b, b ≠ a ∧ reach x r n (e-w) (j-1) r b))

def possible (n e : ℕ) (x z : ℕ → A) : Prop :=
  (mismatches n x z).card ≤ e ∧ Runs n (2*e+1) (2*e+1) z

def jumpIndex (n : ℕ) (z : ℕ → A) (b : ℕ) : ℕ :=
  ((switches n z).filter fun d => d < b).card

open Classical in
def locations (n e : ℕ) (x : ℕ → A) (k : ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun b =>
    ∃ z, possible n e x z ∧ b ∈ switches n z ∧ jumpIndex n z b = k

def estimate (n e : ℕ) (x : ℕ → A) (k : ℕ) : ℕ :=
  (locations n e x k).sup id - e

def stepAt (b i : ℕ) : Bool := decide (b ≤ i)

end RTDMosaic
