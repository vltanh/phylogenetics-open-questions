module

public import PairwiseAmbiguity.Defs

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace PairwiseAmbiguity
open Finset
open scoped Classical

def channel {Q : Type} [Fintype Q] [DecidableEq Q] (s : ℝ) (x y : Q) : ℝ :=
  (if x = y then s else 0) + (1-s)/Fintype.card Q

def pairLaw {Q : Type} [Fintype Q] [DecidableEq Q] (s : ℝ) (x y : Q) : ℝ :=
  channel s x y / Fintype.card Q

abbrev Pattern := Site (Fin 4) Bool

def cfn (s : Split) (a : Fin 4 → ℝ) (b : ℝ) (x : Pattern) : ℝ :=
  ∑ u : Bool, ∑ v : Bool, pairLaw b u v *
    ∏ i, channel (a i) (if leftSide s i then u else v) (x i)

def signOf (x : Bool) : ℝ := if x then 1 else -1

def parity (x : Pattern) : ℝ := ∏ i, signOf (x i)

def expansion (r : PairVector) (h : ℝ) (x : Pattern) : ℝ :=
  (1 + r 0 * signOf (x 0) * signOf (x 1) + r 1 * signOf (x 0) * signOf (x 2) +
    r 2 * signOf (x 0) * signOf (x 3) + r 3 * signOf (x 1) * signOf (x 2) +
    r 4 * signOf (x 1) * signOf (x 3) + r 5 * signOf (x 2) * signOf (x 3) +
    h * parity x) / 16

def blend (w : ℝ) (p q : Pattern → ℝ) (x : Pattern) : ℝ := (1-w)*p x + w*q x

def omits (t : Pattern → ℝ) (k : Fin 4) : Prop :=
  ∀ x y : Pattern, (∀ i, i ≠ k → x i = y i) → t x = t y

def allPlus (x : Pattern) (_ : Unit) : ℕ := if x = (fun _ => true) then 1 else 0

end PairwiseAmbiguity
