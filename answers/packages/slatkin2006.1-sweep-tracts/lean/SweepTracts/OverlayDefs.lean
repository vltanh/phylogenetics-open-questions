module

public import SweepTracts.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

def gaps (Y : ℝ → Bool) : Set ℝ := {t | 0 ≤ t ∧ Y t = false}

def reach (Y : ℝ → Bool) : ℝ := sInf (gaps Y)

def cover (s : ℝ) (Y : ℝ → Bool) (t : ℝ) : Bool := if t < s then true else Y t

def shifted (s : ℝ) (Y : ℝ → Bool) (t : ℝ) : Bool := Y (s+t)

end SweepTracts
