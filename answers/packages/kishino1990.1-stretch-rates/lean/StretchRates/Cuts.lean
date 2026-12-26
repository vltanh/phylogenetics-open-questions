module
public import StretchRates.Tiles
import Mathlib.Tactic
@[expose] public noncomputable section
namespace StretchRates
open Finset
open scoped Classical

def cuts (F : ℕ → ℕ → ℝ) (g : List ℝ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then g [] else ∑ i : Fin n, cuts F (fun l => g (l ++ [F i n])) i
termination_by n
decreasing_by exact i.isLt

def marginal (ρ e : ℝ) (l : List ℝ) :=
  if l = [] then (1-(1-ρ)*e)⁻¹ else visible ρ e id l

end StretchRates
