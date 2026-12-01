module
public import DuplicateQuotient.Charts
public import DuplicateQuotient.Moves
public import DuplicateQuotient.Clades
public import DuplicateQuotient.Obstruction
public import DuplicateQuotient.Exponential
@[expose] public section
open scoped BigOperators
open MeasureTheory
namespace DuplicateQuotient

/-- End-to-end continuous evidence statement in prune/insert coordinates.
    Option.none is the stem attachment, and Option.some j is any other edge.
    Signs are the actual CFN endpoint-spin signs; the bound holds for every such
    incidence table. R is the finite space of base trees before the anchor is added.
    All continuous branch coordinates are integrated, not discretized. -/
theorem continuous_deletion_obstruction {R X I E : Type*}
    [Fintype R] [Nonempty R] [MeasurableSpace X]
    [Fintype I] [Nonempty I] [Fintype E]
    (m : ℕ) (hm : 2 ≤ m)
    (μ : R → Option (Fin (2 * m - 2)) → Measure X)
    [∀ r o, IsProbabilityMeasure (μ r o)]
    (fidelity : X → E → ℝ)
    (s t : R → Option (Fin (2 * m - 2)) → I → E → Bool)
    (hnonneg : ∀ r o, ∀ᵐ x ∂μ r o, ∀ e, 0 ≤ fidelity x e)
    (hbudget : ∀ r o, ∀ᵐ x ∂μ r o, (∑ e, fidelity x e) ≤ 1 / 8)
    (hint : ∀ r o, Integrable
      (fun x => twoSiteFactor (fidelity x) (s r o) (t r o)) (μ r o)) :
    let W := fun r o => 3136 *
      (∫ x, twoSiteFactor (fidelity x) (s r o) (t r o) ∂μ r o)
    (∑ r, W r none) /
      ((∑ r, W r none) + ∑ r, ∑ j, W r (some j)) < 1 / (m : ℝ) := by
  dsimp only
  apply lt_of_le_of_lt
    (insertion_posterior_bound m hm
      (fun r => 3136 * (∫ x, twoSiteFactor (fidelity x) (s r none) (t r none) ∂μ r none))
      (fun r j => 3136 *
        (∫ x, twoSiteFactor (fidelity x) (s r (some j)) (t r (some j)) ∂μ r (some j)))
      (fun r => scaled_evidence_bounds (μ r none) fidelity (s r none) (t r none)
        (hnonneg r none) (hbudget r none) (hint r none))
      (fun r j => (scaled_evidence_bounds (μ r (some j)) fidelity (s r (some j))
        (t r (some j)) (hnonneg r (some j)) (hbudget r (some j)) (hint r (some j))).1))
    (deletion_bound_strict m hm)

end DuplicateQuotient
