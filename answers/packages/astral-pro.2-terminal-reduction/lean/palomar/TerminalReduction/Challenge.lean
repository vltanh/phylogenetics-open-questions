import TerminalReduction.Model

open scoped BigOperators
open MeasureTheory
open scoped Classical

namespace TerminalReductionDraft
open TerminalReduction

variable {v w n : ℕ} {base : GeneTree v n} {full : GeneTree w n}

theorem exterior_cost_offset (E : PendantExpansion base full)
    (hb : IsBinaryTree base) (hf : IsBinaryTree full) (r : Edge base) :
    rootScore (E.liftEdge r) = rootScore r + (w-v)/2 := by
  sorry

theorem interior_roots_excluded (E : PendantExpansion base full)
    (hb : IsBinaryTree base) (hf : IsBinaryTree full)
    (r : Edge full) (hr : ¬ E.retained r) :
    rootScore (E.liftEdge E.stemEdge) < rootScore r := by
  sorry

theorem retained_quartet_classes (E : PendantExpansion base full)
    (hb : IsBinaryTree base) (hf : IsBinaryTree full)
    (r : Edge base) (Q : Quartet n) (s : Split) :
    classes (E.liftEdge r) Q s = (classes r Q s).image (fun x => x.map E.keep) := by
  sorry

theorem survival_union_bound (s : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) (m : ℕ) :
    1 - (1-s)^m ≤ (m : ℝ) * s := by
  sorry

variable {Ω : Type*} [MeasurableSpace Ω]

theorem terminal_uniform_margin (M : BoundaryModel Ω n) (S : Quartet n → Split)
    (h : BoundaryLaws M S) (Q : Quartet n) :
    survivalProduct M Q * uniformCoefficient M Q ≤ sensitiveMargin M Q := by
  sorry

theorem survival_sensitive_expectation (M : BoundaryModel Ω n) (S : Quartet n → Split)
    (h : BoundaryLaws M S) (Q : Quartet n) :
    (∫ x, lower M Q x ∂M.law) = sensitiveMargin M Q := by
  sorry

theorem simultaneous_iid_margin_bound (M : BoundaryModel Ω n) (S : Quartet n → Split)
    (h : BoundaryLaws M S) (k : ℕ) (hk : 0 < k)
    (positive : ∀ Q, 0 < sensitiveMargin M Q) :
    ((Measure.pi (fun _ : Fin k => M.law)) {xs | marginFailure M xs}).toReal ≤
      ∑ Q : Quartet n, (∫ x, (total M x)^2 ∂M.law) /
        ((k : ℝ) * (sensitiveMargin M Q)^2) := by
  sorry

end TerminalReductionDraft
