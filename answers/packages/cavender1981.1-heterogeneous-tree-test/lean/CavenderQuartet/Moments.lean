module
public import CavenderQuartet.Sign
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CavenderQuartet
open Finset
open scoped Classical

set_option maxHeartbeats 7000000

lemma tree_moments (p : Fin 4 → ℝ) (t : ℝ) :
    moments (treeLaw .split12 p t) =
      ![p 0*p 1, p 0*p 2*t, p 0*p 3*t, p 1*p 2*t, p 1*p 3*t, p 2*p 3,
        p 0*p 1*p 2*p 3] := by
  funext k
  unfold treeLaw kernel
  rw [conditional (b := fun (u : Bool × Bool) i =>
    p i * sign (if side .split12 i then u.1 else u.2))]
  fin_cases k <;>
    norm_num [Fintype.sum_prod_type, Fin.prod_univ_four, select, side, sign] <;> ring

theorem cycle_moments (z : CycleParameters) :
    moments (cycleLaw z) = cycleMomentFormula z := by
  funext k
  unfold cycleLaw kernel
  rw [conditional (b := fun (u : Pattern) i => z (pendantIndex i) * sign (u i))]
  rw [sum_pattern]
  fin_cases k <;>
    norm_num [Fin.prod_univ_four, select, sign, pendantIndex, cycleMomentFormula] <;>
    ring

end CavenderQuartet
