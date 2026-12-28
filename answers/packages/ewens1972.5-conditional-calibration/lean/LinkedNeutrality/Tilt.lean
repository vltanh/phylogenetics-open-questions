module
public import LinkedNeutrality.Models
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LinkedNeutrality
open Finset
open scoped Classical

def tilt (p q : ℝ) (n j : ℕ) :=
  p^j*q^(n-j)+q^j*p^(n-j)

def cell (s t d : ℝ) (i j : Bool) :=
  (if i then s else 1-s) * (if j then t else 1-t) + if i = j then d else -d

def flip (u x : ℝ) := u+(1-2*u)*x

def linked (s t d u r : ℝ) := cell (flip u s) (flip u t) ((1-r)*(1-2*u)^2*d)

def replaceBit (u : ℝ) (i j : Bool) := if i = j then 1-u else u

end LinkedNeutrality
