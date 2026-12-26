module

public import PathConfidence.Defs

public section

namespace PathConfidence

open scoped BigOperators

theorem equal_labeled_counts_equal_weight {E : Type} [DecidableEq E] (w : E → ℝ)
    (p q : List E) (h : ∀ e, p.count e = q.count e) : pathWeight w p = pathWeight w q := by
  sorry

theorem quota_bounds (coverage : ℝ) (hc : coverage ≤ 1) (n : ℕ) :
    quota coverage n ≤ n ∧ coverage * (n : ℝ) ≤ quota coverage n := by
  sorry

theorem grouped_coverage {P G : Type} [Fintype G] [DecidableEq G]
    (U A : Finset P) (group : P → G) (w : G → ℝ) (coverage : ℝ)
    (hw : ∀ g, 0 ≤ w g)
    (ha : ∀ g, quota coverage (fiber U group g).card ≤ (fiber A group g).card) :
    coverage * (∑ p ∈ U, w (group p)) ≤ ∑ p ∈ A, w (group p) := by
  sorry

theorem conditional_path_coverage {P G E : Type} [Fintype G] [DecidableEq G] [DecidableEq E]
    (U A : Finset P) (group : P → G) (edges : P → List E) (w : E → ℝ)
    (coverage : ℝ) (hA : A ⊆ U)
    (hw : ∀ e, 0 ≤ w e)
    (hg : ∀ ⦃p q⦄, p ∈ U → q ∈ U → group p = group q →
      ∀ e, (edges p).count e = (edges q).count e)
    (ha : ∀ g, quota coverage (fiber U group g).card ≤ (fiber A group g).card)
    (ht : 0 < ∑ p ∈ U, pathWeight w (edges p)) :
    coverage ≤ (∑ p ∈ A, pathWeight w (edges p)) / (∑ p ∈ U, pathWeight w (edges p)) := by
  sorry

theorem projection_preserves_mass {P B : Type} [DecidableEq B]
    (U A : Finset P) (project : P → B) (mass : P → ℝ)
    (hA : A ⊆ U) (hm : ∀ p, 0 ≤ mass p) :
    (∑ p ∈ A, mass p) ≤ ∑ p ∈ U.filter (fun p => project p ∈ A.image project), mass p := by
  sorry

end PathConfidence
