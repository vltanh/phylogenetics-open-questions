module

public import Bicomb.Model

@[expose] public noncomputable section

namespace Bicomb

theorem oddProd_pos (n : ℕ) : 0 < oddProd n :=
  Finset.prod_pos fun i _ => by positivity

theorem oddProd_succ (n : ℕ) : oddProd (n+1) = oddProd n * (2*(n:ℝ)+1) :=
  Finset.prod_range_succ _ _

theorem oddProd_zero : oddProd 0 = 1 := by simp [oddProd]

theorem pda_value {x : Labels} {h : Hierarchy} (hb : Binary x h) :
    pdaLaw x h = 1 / oddProd (x.card - 1) := by
  simp [pdaLaw, hb, oddProd]

end Bicomb
