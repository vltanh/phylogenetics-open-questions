module

public import RateThreshold.BalancedSeparation

@[expose] public section

set_option autoImplicit false

namespace RateThreshold

theorem balanced_mixture_bounds {ι : Type*} (I : Finset ι) (w x z y : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    (∑ i ∈ I, w i * balancedMean (x i) (z i) (y i)) ≤
      balancedMixtureMean I w x z y ∧
    balancedMixtureMean I w x z y ≤
      ∑ i ∈ I, w i * balancedCrossMean (x i) (z i) (y i) := by
  have hleft : (∑ i ∈ I, w i * balancedPendant (x i) (z i) (y i)) ≤
      min (∑ i ∈ I, w i * balancedCross (x i) (z i) (y i))
        (∑ i ∈ I, w i * balancedSame (x i) (z i) (y i)) := by
    apply le_min
    · apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hw i hi)
    · apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hw i hi)
  have hright : (∑ i ∈ I, w i * balancedPendant (z i) (x i) (y i)) ≤
      min (∑ i ∈ I, w i * balancedCross (z i) (x i) (y i))
        (∑ i ∈ I, w i * balancedSame (z i) (x i) (y i)) := by
    apply le_min
    · apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hw i hi)
    · apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hw i hi)
  have hsum : (∑ i ∈ I, w i * balancedMean (x i) (z i) (y i)) =
      ((∑ i ∈ I, w i * balancedPendant (x i) (z i) (y i)) +
        (∑ i ∈ I, w i * balancedPendant (z i) (x i) (y i)))/2 := by
    simp only [balancedMean, mul_div, mul_add, ← Finset.sum_div, Finset.sum_add_distrib]
  have hcross : (∑ i ∈ I, w i * balancedCrossMean (x i) (z i) (y i)) =
      ((∑ i ∈ I, w i * balancedCross (x i) (z i) (y i)) +
        (∑ i ∈ I, w i * balancedCross (z i) (x i) (y i)))/2 := by
    simp only [balancedCrossMean, mul_div, mul_add, ← Finset.sum_div, Finset.sum_add_distrib]
  have hleft' := min_le_left (∑ i ∈ I, w i * balancedCross (x i) (z i) (y i))
    (∑ i ∈ I, w i * balancedSame (x i) (z i) (y i))
  have hright' := min_le_left (∑ i ∈ I, w i * balancedCross (z i) (x i) (y i))
    (∑ i ∈ I, w i * balancedSame (z i) (x i) (y i))
  unfold balancedMixtureMean
  constructor <;> linarith

theorem balanced_finite_mixture_separation {ι : Type*}
    (I : Finset ι) (w u v y : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hu : ∀ i ∈ I, 0 < u i ∧ u i < 1)
    (hv : ∀ i ∈ I, 0 < v i ∧ v i < 1)
    (hy : ∀ i ∈ I, 0 ≤ y i ∧ y i ≤ u i * v i)
    (hpos : ∃ i ∈ I, 0 < w i) :
    (∑ i ∈ I, w i * balancedFalse ((u i)^6) ((v i)^6) (y i)) <
      balancedMixtureMean I w (fun i => (u i)^6) (fun i => (v i)^6) y / 3 ∧
    balancedMixtureMean I w (fun i => (u i)^6) (fun i => (v i)^6) y / 3 <
      ∑ i ∈ I, w i * balancedTrue ((u i)^6) ((v i)^6) (y i) := by
  have hm := balanced_mixture_bounds I w (fun i => (u i)^6) (fun i => (v i)^6) y hw
  have hfalse : (∑ i ∈ I, w i * balancedFalse ((u i)^6) ((v i)^6) (y i)) <
      ∑ i ∈ I, w i * (balancedMean ((u i)^6) ((v i)^6) (y i)/3) := by
    apply Finset.sum_lt_sum
    · intro i hi
      have h := (balanced_separation (hu i hi).1 (hu i hi).2
        (hv i hi).1 (hv i hi).2 (hy i hi).1 (hy i hi).2).1
      exact mul_le_mul_of_nonneg_left h.le (hw i hi)
    · obtain ⟨i,hi,hiw⟩ := hpos
      have h := (balanced_separation (hu i hi).1 (hu i hi).2
        (hv i hi).1 (hv i hi).2 (hy i hi).1 (hy i hi).2).1
      exact ⟨i,hi,mul_lt_mul_of_pos_left h hiw⟩
  have htrue : (∑ i ∈ I, w i * (balancedCrossMean ((u i)^6) ((v i)^6) (y i)/3)) <
      ∑ i ∈ I, w i * balancedTrue ((u i)^6) ((v i)^6) (y i) := by
    apply Finset.sum_lt_sum
    · intro i hi
      have h := (balanced_cross_separation (hu i hi).1 (hu i hi).2
        (hv i hi).1 (hv i hi).2 (hy i hi).1 (hy i hi).2).2
      exact mul_le_mul_of_nonneg_left h.le (hw i hi)
    · obtain ⟨i,hi,hiw⟩ := hpos
      have h := (balanced_cross_separation (hu i hi).1 (hu i hi).2
        (hv i hi).1 (hv i hi).2 (hy i hi).1 (hy i hi).2).2
      exact ⟨i,hi,mul_lt_mul_of_pos_left h hiw⟩
  simp only [mul_div, ← Finset.sum_div] at hfalse htrue
  constructor <;> linarith [hm.1,hm.2]

end RateThreshold
