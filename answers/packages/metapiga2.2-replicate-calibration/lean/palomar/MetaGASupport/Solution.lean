import MetaGASupport.Defs

noncomputable section

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory

namespace MetaGASupportChallenge

open MetaGASupport

theorem quartet_stopping_bias (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    (∑ path : Fin 3 → Bool, pathMass p path * stoppedSupport path) =
      p + p * (1 - p) * (2 * p - 1) / 3 := by
  sorry

theorem shared_split_dilution {A : Type} (shown common : Finset A)
    (hsub : common ⊆ shown) (f g : A → ℝ)
    (hpos : ∀ a ∈ shown, 0 ≤ f a ∧ 0 ≤ g a)
    (hcommon : ∀ a ∈ common, f a = g a) :
    mre shown f g ≤ ((shown.card : ℝ) - common.card) / shown.card := by
  sorry

theorem uniform_beta_integral (n k : ℕ) (hk : k ≤ n) :
    (∫ p in (0 : ℝ)..1, likelihood n k p) = betaMixture n k := by
  sorry

theorem finite_horizon_run_audit (horizon : ℕ) (p α : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hα : 0 < α ∧ α < 1) :
    crossingMass horizon p α ≤ α := by
  sorry

theorem five_taxon_split_feasibility (m : FiveSplit → ℝ) (hm : ∀ u, 0 ≤ m u) :
    (∃ w, law w ∧ ∀ u, splitMass w u = m u) ↔
      (∑ u, m u) = 2 ∧
        ∀ I : Finset FiveSplit, independent I → (∑ u ∈ I, m u) ≤ ∑ u ∈ neighbors I, m u := by
  sorry

theorem five_taxon_incidence_row_rank (c : FiveSplit → ℝ)
    (h : ∀ u v, adjacent u v → c u + c v = 0) :
    ∀ u, c u = 0 := by
  sorry

theorem same_splits_disjoint_laws :
    ∃ w z, law w ∧ law z ∧ (∀ u, splitMass w u = splitMass z u) ∧ treeTV w z = 1 := by
  sorry

theorem same_splits_full_support (η : ℝ) (hη : 0 < η ∧ η < 1) :
    ∃ w z, law w ∧ law z ∧ fullSupport w ∧ fullSupport z ∧
      (∀ u, splitMass w u = splitMass z u) ∧ treeTV w z = 1 - η := by
  sorry

end MetaGASupportChallenge
