module

public import LocusQuartets.Six

@[expose] public noncomputable section

namespace LocusQuartets.Six

open Filter Topology MeasureTheory

variable (p : Rates) (agg : Bool) {B T : Tree}

theorem of_criterion {p : Rates} {agg : Bool}
    (h : p.Criterion agg pairs B T (fun U => U = T)) : Predicts p agg B T := by
  filter_upwards [h.common_window,p.load_small,time_pos] with t hp hs ht
  intro Ω _ μ _ W ho
  exact h.success ht hs hp ho

theorem threshold_low (ht : FalseTree T) (h : p.u < p.threshold agg) : Predicts p agg B T := by
  exact of_criterion (p.false_criterion agg h ht.1 (false_preference ht))

theorem threshold_high (hb : TrueTree B) (h : p.threshold agg < p.u) : Predicts p agg B B := by
  exact of_criterion (p.true_criterion agg h hb.1)

/-- At zero quadratic coefficient, the true and selected topologies have
different central splits. The assertion holds for both scoring rules. -/
theorem counterexample (h : p.u = 0) :
    ∃ B T : Tree, TrueTree B ∧ FalseTree T ∧ T ≠ B ∧ ∀ r, Predicts p r B T := by
  obtain ⟨B,T,hb,ht⟩ := exists_trees
  exact ⟨B,T,hb,ht,distinct_trees hb ht,fun r =>
    threshold_low p r ht (h ▸ p.threshold_pos r)⟩

/-- Agglomeration and exclusion alone can select different topologies
under the same rates and branch lengths. -/
theorem separation (hl : p.threshold true < p.u) (hu : p.u < p.threshold false) :
    ∃ B T : Tree, TrueTree B ∧ FalseTree T ∧ T ≠ B ∧
      Predicts p true B B ∧ Predicts p false B T := by
  obtain ⟨B,T,hb,ht⟩ := exists_trees
  exact ⟨B,T,hb,ht,distinct_trees hb ht,threshold_high p true hb hl,
    threshold_low p false ht hu⟩

theorem separation_exists (b m c : ℝ) (hb : 0 < b) (hm : 0 ≤ m) (hc : 0 < c) :
    ∃ u : ℝ, ∃ hu : 0 ≤ u,
      let r : Rates := ⟨6,b,m,c,u,le_rfl,hb,hm,hc,hu,.inr rfl⟩
      r.threshold true < u ∧ u < r.threshold false ∧
        ∃ B T : Tree, TrueTree B ∧ FalseTree T ∧ T ≠ B ∧
          Predicts r true B B ∧ Predicts r false B T := by
  let base : Rates := ⟨6,b,m,c,0,le_rfl,hb,hm,hc,le_rfl,.inr rfl⟩
  obtain ⟨u,hl,hu⟩ := exists_between base.threshold_order
  have h : 0 ≤ u := (base.threshold_pos true).le.trans hl.le
  let r : Rates := ⟨6,b,m,c,u,le_rfl,hb,hm,hc,h,.inr rfl⟩
  exact ⟨u,h,hl,hu,separation r hl hu⟩

end LocusQuartets.Six
