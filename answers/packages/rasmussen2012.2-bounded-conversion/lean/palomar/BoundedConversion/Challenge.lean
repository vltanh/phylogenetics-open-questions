import BoundedConversion.Model

open scoped BigOperators Matrix
open Matrix

namespace BoundedConversionDraft
open BoundedConversion

theorem founder_map_preserves_count {D E : Type*} [Fintype D] [DecidableEq D]
    [Fintype E] [DecidableEq E] (a : D → ℕ) (dest : D → E)
    (cap : D → Option ℕ) (h : admissible a cap) :
    occupancy (merge dest a) = occupancy a := by
  sorry

theorem coalescence_lumping (m : ℕ) (c : ℝ) :
    (∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, c) =
      ((m.choose 2 : ℕ) : ℝ) * c := by
  sorry

theorem migration_lumping (m : ℕ) (q : ℝ) :
    (∑ _ : Fin m, q) = (m : ℝ) * q := by
  sorry

theorem zero_migration_region_factorization {R X : Type*} [Fintype R] [DecidableEq R]
    [Fintype X] [DecidableEq X] (w : R → X → ℝ) (A : R → Finset X) (x : R → X)
    (h : ∀ r, 0 < finiteMass (w r) (A r)) :
    (∏ r, finiteCondition (w r) (A r) (x r)) =
      (∏ r, if x r ∈ A r then w r (x r) else 0) /
      (∏ r, finiteMass (w r) (A r)) := by
  sorry

theorem conditional_row_sums_to_one {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (g : I → ℝ) (i : I) (hP : stochastic P)
    (hg : ∀ j, 0 ≤ g j) (h : 0 < continuation P g i) :
    (∑ j, conditionalStep P g i j) = 1 := by
  sorry

theorem rational_uniformization_enclosure {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (g : I → ℝ) (i : I) (hP : stochastic P)
    (hg : ∀ j, g j ∈ Set.Icc 0 1)
    (z : ℝ) (hz : 0 ≤ z) (J : ℕ) (hJ : z < ((J+2 : ℕ) : ℝ)) :
    truncatedAction P g z J i / (mass z J + scalarTailBound z J) ≤ totalAction P g z i ∧
      totalAction P g z i ≤ (truncatedAction P g z J i + scalarTailBound z J) / mass z J := by
  sorry

theorem conditioned_truncation_tv {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (A keep : Finset I) (h : ∀ i, 0 ≤ w i)
    (hA : 0 < finiteMass w A) (hKeep : 0 < finiteMass w (A ∩ keep)) :
    totalVariation (finiteCondition w A) (finiteCondition w (A ∩ keep)) =
      finiteMass w (A \ keep) / finiteMass w A := by
  sorry

end BoundedConversionDraft
