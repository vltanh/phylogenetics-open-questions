module
public import MixtureRisk.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MixtureRisk
open Finset
open scoped Classical

def signal (i : Bool) : ℝ := if i then 7/8 else (7/8)^16
def centre : ℝ := ((7:ℝ)/8+(7/8)^16)/2
def seed := star (X := Fin 4) (fun _ => 1/2) signal signal
def noise := excess (X := Fin 4) centre centre

end MixtureRisk
