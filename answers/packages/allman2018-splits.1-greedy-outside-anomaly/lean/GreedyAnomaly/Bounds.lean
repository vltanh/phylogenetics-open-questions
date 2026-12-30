module

public import GreedyAnomaly.Main
public import GreedyAnomaly.Rooted
public import GreedyAnomaly.Priorities

@[expose] public section
namespace GreedyAnomaly

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem unrooted_margins : Margins unrooted := by
  unfold unrooted
  rw [computed_rows]
  unfold Margins
  decide +kernel

theorem both_witnesses {w : Witness} (h : w = rooted ∨ w = unrooted)
    {k : Nat} (p : Event k → ℝ) (η : ℝ)
    (hη : 2 * η < (w.gap : ℝ)) (he : ∀ i, |p i - ideal w i| ≤ η) :
    Priorities w p := by
  have hw : Margins w := h.elim (fun e => e.symm ▸ rooted_margins)
    (fun e => e.symm ▸ unrooted_margins)
  exact coordinate_stability hw p η hη he

end GreedyAnomaly
