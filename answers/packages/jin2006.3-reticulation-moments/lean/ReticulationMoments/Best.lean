module

public import ReticulationMoments.Loss

public import ReticulationMoments.Inference

set_option autoImplicit false

@[expose] public section

namespace ReticulationMoments.Proof

open MeasureTheory Finset

noncomputable section

variable {R I : Type} {X : I → Type}

open scoped Classical

variable [Fintype R] [Fintype I] [DecidableEq R]

lemma reveal_at (m : Model R I X) (s : Path m) (g : Point R) :
    observation (reveal m) s g = trial m (successes m s) g := by
  rw [path_expansion]
  have h (t : Path m) : kernel (reveal m) t s = if s = t then 1 else 0 := by
    change (∏ i, if s i = t i then (1:ℝ) else 0) = _
    rw [Fintype.prod_boole]
    simp [funext_iff]
  change (∑ t : Path m, kernel (reveal m) t s * trial m (successes m t) g) = _
  simp [h]

lemma path_nn (m : Model R I X) (x : ∀ i, X i)
    (pos : ∀ i s, 0 ≤ m.emission i (x i) s)
    (s : Path m) (g : Point R) : 0 ≤ pathScore m x s g := by
  refine mul_nonneg (prod_nonneg fun i _ => pos i _) (prod_nonneg fun r _ => ?_)
  exact mul_nonneg (pow_nonneg (g r).property.1 _)
    (pow_nonneg (sub_nonneg.mpr (g r).property.2) _)

theorem best_sandwich (m : Model R I X) (x : ∀ i, X i)
    (pos : ∀ i s, 0 ≤ m.emission i (x i) s) (μ : Law R)
    (marginal : R → ProbabilityMeasure Probability) (indep : ProductMoments μ marginal)
    (once : ∀ r, degree m r ≤ 1) (g : Point R)
    (mean : ∀ r, (g r : ℝ) = marginalMoment (marginal r) 1) :
    bestScore m x g ≤ (∫ h, bestScore m x h ∂(μ : Measure (Point R))) ∧
      (∫ h, bestScore m x h ∂(μ : Measure (Point R))) ≤ observation m x g := by
  have cont (s) : Continuous (pathScore m x s) := by
    unfold pathScore trial
    fun_prop
  have cb : Continuous (bestScore m x) := Continuous.finset_sup' _ (fun s _ => cont s)
  constructor
  · rw [bestScore,Finset.sup'_apply]
    refine Finset.sup'_le _ _ fun s _ => ?_
    have h : (∫ t, pathScore m x s t ∂(μ : Measure (Point R))) = pathScore m x s g := by
      unfold pathScore
      rw [integral_const_mul]
      congr 1
      change profileProb m μ (successes m s) = _
      rw [← direct, fresh_draws_equal_means (reveal m) μ marginal indep once g mean, reveal_at]
    rw [← h]
    exact integral_mono (compact_int μ (cont s)) (compact_int μ cb)
      (le_sup' (pathScore m x) (mem_univ s))
  rw [← fresh_draws_equal_means m μ marginal indep once g mean x]
  apply integral_mono (compact_int μ cb) (compact_int μ (obs_continuous m x))
  intro t
  rw [bestScore,Finset.sup'_apply,path_expansion]
  change _ ≤ ∑ s, pathScore m x s t
  exact Finset.sup'_le _ _ fun s hs => single_le_sum (fun u _ => path_nn m x pos u t) hs

end

end ReticulationMoments.Proof
