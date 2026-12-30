module

public import LocusQuartets.Six

@[expose] public noncomputable section

namespace LocusQuartets.Six

open Filter Topology MeasureTheory

variable (p : Rates) (agg : Bool) {B T : Tree}

theorem threshold_low (ht : FalseTree T) (h : p.u < p.threshold agg) : Predicts p agg B T := by
  sorry

theorem threshold_high (hb : TrueTree B) (h : p.threshold agg < p.u) : Predicts p agg B B := by
  sorry

/-- At zero quadratic coefficient, the true and selected topologies have
different central splits. The assertion holds for both scoring rules. -/
theorem counterexample (h : p.u = 0) :
    ∃ B T : Tree, TrueTree B ∧ FalseTree T ∧ T ≠ B ∧ ∀ r, Predicts p r B T := by
  sorry

/-- Agglomeration and exclusion alone can select different topologies
under the same rates and branch lengths. -/
theorem separation (hl : p.threshold true < p.u) (hu : p.u < p.threshold false) :
    ∃ B T : Tree, TrueTree B ∧ FalseTree T ∧ T ≠ B ∧
      Predicts p true B B ∧ Predicts p false B T := by
  sorry

theorem separation_exists (b m c : ℝ) (hb : 0 < b) (hm : 0 ≤ m) (hc : 0 < c) :
    ∃ u : ℝ, ∃ hu : 0 ≤ u,
      let r : Rates := ⟨6,b,m,c,u,le_rfl,hb,hm,hc,hu,.inr rfl⟩
      r.threshold true < u ∧ u < r.threshold false ∧
        ∃ B T : Tree, TrueTree B ∧ FalseTree T ∧ T ≠ B ∧
          Predicts r true B B ∧ Predicts r false B T := by
  sorry

end LocusQuartets.Six
