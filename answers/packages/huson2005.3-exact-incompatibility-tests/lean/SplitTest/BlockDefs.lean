module

public import SplitTest.SiteDefs

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

/-- Binary blocks for a star and a local perturbation with unknown location. -/
abbrev Slot := Bool × Bool
abbrev Word := Bool × Bool × Bool × Bool
abbrev Taxon (m : ℕ) := Fin m × Slot
abbrev Pattern (m : ℕ) := Fin m → Word

def bit (w : Word) (a : Slot) :=
  if a.1 then (if a.2 then w.2.2.2 else w.2.2.1) else (if a.2 then w.2.1 else w.1)

def spin (w : Word) (a : Slot) : ℝ := if bit w a then -1 else 1

def errorBit (b : Bool) : ℝ := if b then 1/4 else 3/4

def base (w : Word) :=
  errorBit w.1 * errorBit w.2.1 * errorBit w.2.2.1 * errorBit w.2.2.2

def flipBD (w : Word) : Word := (w.1,!w.2.1,w.2.2.1,!w.2.2.2)
def flipCD (w : Word) : Word := (w.1,w.2.1,!w.2.2.1,!w.2.2.2)
def flipBC (w : Word) : Word := (w.1,!w.2.1,!w.2.2.1,w.2.2.2)

/-- Joint mass of the B,D and C,D flips is u. Each has marginal mass t. -/
def altered (t u : ℝ) (w : Word) :=
  (1 - 2*t + u) * base w + (t-u) * (base (flipBD w) + base (flipCD w)) +
    u * base (flipBC w)

def localRatio (t u : ℝ) (w : Word) := altered t u w / base w

def chi (t u : ℝ) := (104*t^2 - 160*t*u + 96*u^2) / 9

def Sparse (t u : ℝ) := 0 < t ∧ t ≤ 1/4 ∧ 0 ≤ u ∧ u ≤ t^2

variable {m n : ℕ}

def corr (x : Pattern m) : Table (Taxon m) :=
  fun a b => spin (x a.1) a.2 * spin (x b.1) b.2

def star (m : ℕ) (x : Pattern m) := ∏ i, base (x i)

def change (t u : ℝ) (j : Fin m) (x : Pattern m) :=
  ∏ i, (if i = j then altered t u else base) (x i)

def ratio (t u : ℝ) (j : Fin m) (x : Fin n → Pattern m) := ∏ i, localRatio t u (x i j)

def admissible {A : Type} (φ : A → ℝ) := ∀ x, φ x ∈ Set.Icc 0 1

end SplitTest
