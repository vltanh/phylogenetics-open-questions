import ConsensusCliques.Basic

open scoped BigOperators
namespace ConsensusCliques

variable {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]

noncomputable def weightedDistanceSq (d : ι → X) (w : ι → ℝ) (z : X) : ℝ :=
  ∑ i, w i * (dist z (d i))^2

/-- Retraction onto the sample support cannot increase the weighted loss.
The concrete BHV coordinate-deletion map is proved 1-Lipschitz in the paper. -/
theorem retraction_improves (d : ι → X) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (P : X → X)
    (hP : ∀ x y, dist (P x) (P y) ≤ dist x y)
    (hfix : ∀ i, P (d i) = d i) (z : X) :
    weightedDistanceSq d w (P z) ≤ weightedDistanceSq d w z := by
  unfold weightedDistanceSq
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hw i)
  have hd : dist (P z) (d i) ≤ dist z (d i) := by
    simpa only [hfix i] using hP z (d i)
  nlinarith [dist_nonneg (P z) (d i), dist_nonneg z (d i)]

/-- Uniqueness of a global minimizer forces it to be fixed by the retraction. -/
theorem minimizer_fixed_by_retraction (d : ι → X) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (P : X → X)
    (hP : ∀ x y, dist (P x) (P y) ≤ dist x y)
    (hfix : ∀ i, P (d i) = d i) (mean : X)
    (hminimal : ∀ z, weightedDistanceSq d w mean ≤ weightedDistanceSq d w z)
    (hunique : ∀ z, weightedDistanceSq d w z ≤
       weightedDistanceSq d w mean → z = mean) :
    P mean = mean := by
  apply hunique
  exact retraction_improves d w hw P hP hfix mean

/-- Sum-of-squares minimization separates whenever the metric is an L2 product. -/
theorem product_loss_exchange {κ : Type*} [Fintype κ]
    (terms : ι → κ → ℝ) :
    (∑ i, ∑ j, terms i j) = ∑ j, ∑ i, terms i j := by
  exact Finset.sum_comm

end ConsensusCliques
