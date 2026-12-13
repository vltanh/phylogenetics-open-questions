import CactusChainThreshold.Defs

noncomputable section

namespace CactusChainThreshold

variable {Row Col : Type} [Fintype Row] [Fintype Col] [DecidableEq Row] [DecidableEq Col]

theorem cycle_has_fixed_support (m : Input Row Col) (h : ShortCollinear m)
    (f : Refinement Row Col) (refinement : refines m f)
    (e g : Edge Row Col) (present : e ∈ usedEdges f) (same : g ∈ cycle m f e) :
    support e = support g := by
  sorry

theorem packing_is_realized (m : Input Row Col) (h : ShortCollinear m)
    (groups : Finset (Finset Row)) (packing : rowPacking m groups) :
    feasible m false (buildRefinement m groups) ∧
      weight (buildRefinement m groups) = packingWeight m groups := by
  sorry

theorem exact_packing (m : Input Row Col) (h : ShortCollinear m) :
    optimum m false = packingOpt m false := by
  sorry

theorem pairs_and_triples_suffice (m : Input Row Col) :
    packingOpt m true = packingOpt m false := by
  sorry

theorem real_simplex_condition (m : Input Row Col) (cap : ℕ)
    (bounded : ∀ r, (m.available r).card ≤ cap) (i j k : Row)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (triple : admissible m {i, j, k}) :
    admissible m {i, j} ∧ admissible m {i, k} ∧ admissible m {j, k} ∧
    realCost m cap {i, j} + realCost m cap {i, k} + realCost m cap {j, k} ≤
      2 * realCost m cap {i, j, k} := by
  sorry

theorem stub_inclusive_optimum (m : Input Row Col) (h : ShortCollinear m) :
    ((∃ f, feasible m true f) ↔ m.threshold ≤ (common m Finset.univ).card) ∧
    (m.threshold ≤ (common m Finset.univ).card →
      optimum m true = Fintype.card Row * (common m Finset.univ).card) := by
  sorry

theorem original_short_cycles_can_be_rebuilt (alpha : ℕ) (large : 2 ≤ alpha) :
    let m := shortCycleExample alpha
    (∀ e ∈ usedEdges (fullRefinement m), length m (fullRefinement m) e < alpha) ∧
    optimum m false = 2 * alpha ∧ ¬∃ f, feasible m true f := by
  sorry

end CactusChainThreshold
