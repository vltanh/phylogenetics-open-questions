import UnknownThresholds.Core

namespace UnknownThresholds

/-- Deleting an unknown leaf preserves precisely the optima of the remaining problem;
    its state in every optimum equals the parent's state. -/
theorem pendant_optimal_iff {α : Type*} (base : α → ℝ) (parent : α → Bool)
    (x : α) (s : Bool) («λ» : ℝ) (hRatio : 0 < «λ») :
    (∀ y t, base x + directedCost «λ» (parent x) s ≤
      base y + directedCost «λ» (parent y) t) ↔
      (∀ y, base x ≤ base y) ∧ s = parent x := by
  constructor
  · intro h
    have hnonneg := (unknown_leaf «λ» hRatio (parent x) s).1
    have hself := h x (parent x)
    have hzero : directedCost «λ» (parent x) s = 0 := by
      have hsame : directedCost «λ» (parent x) (parent x) = 0 := by simp [directedCost]
      rw [hsame] at hself
      linarith
    have hs : s = parent x := ((unknown_leaf «λ» hRatio (parent x) s).2.mp hzero).symm
    refine ⟨?_, hs⟩
    intro y
    have hy := h y (parent y)
    simpa [hs, directedCost] using hy
  · rintro ⟨hbase, rfl⟩
    intro y t
    have hnonneg := (unknown_leaf «λ» hRatio (parent y) t).1
    have hb := hbase y
    have hself : directedCost «λ» (parent x) (parent x) = 0 := by simp [directedCost]
    rw [hself]
    linarith

section FiniteInput
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem fill_valid (unknown fixed x : V → Bool) : Valid unknown fixed (fill unknown fixed x) := by
  intro v hv
  simp [fill, hv]

theorem fill_of_valid (unknown fixed x : V → Bool) (hx : Valid unknown fixed x) :
    fill unknown fixed x = x := by
  funext v
  cases hu : unknown v
  · simpa [fill, hu] using (hx v hu).symm
  · simp [fill, hu]

theorem edge_kernel_expansion (unknown fixed x : V → Bool) (θ : ℝ) (e : V × V) :
    normalizedCost θ (fill unknown fixed x e.1) (fill unknown fixed x e.2) =
      edgeConstant unknown fixed θ e +
      (∑ v : V, edgeCoefficient unknown fixed θ e v * bit (x v)) +
      edgeInternal unknown x e := by
  classical
  have hsum : (∑ v : V, edgeCoefficient unknown fixed θ e v * bit (x v)) =
      (if unknown e.1 then
        (if unknown e.2 then θ else (1-2*bit (fixed e.2))+θ) else 0) * bit (x e.1) +
      (if unknown e.2 then
        (if unknown e.1 then -θ else (1-2*bit (fixed e.1))-θ) else 0) * bit (x e.2) := by
    simp [edgeCoefficient, add_mul, Finset.sum_add_distrib, ite_mul]
  rw [hsum]
  cases h0 : unknown e.1 <;> cases h1 : unknown e.2 <;>
    cases hx : x e.1 <;> cases hy : x e.2 <;>
    cases hf : fixed e.1 <;> cases hg : fixed e.2 <;>
    simp [fill, edgeConstant, edgeInternal, normalizedCost, change, bit, h0, h1, hx, hy, hf, hg] <;>
    ring

theorem normalized_kernel (E : Finset (V × V)) (unknown fixed x : V → Bool) (θ : ℝ) :
    (∑ e ∈ E, normalizedCost θ (fill unknown fixed x e.1) (fill unknown fixed x e.2)) =
      kernelEnergy E unknown fixed θ x := by
  simp_rw [edge_kernel_expansion]
  unfold kernelEnergy
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  exact (Finset.sum_mul _ _ _).symm

theorem original_kernel_scale (E : Finset (V × V)) (unknown fixed x : V → Bool)
    («λ» : ℝ) (hRatio : 0 < «λ») :
    (1 + «λ») * kernelEnergy E unknown fixed ((«λ»-1)/(«λ»+1)) x =
      2 * originalEnergy E «λ» (fill unknown fixed x) := by
  rw [← normalized_kernel, originalEnergy, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  exact normalized_edge «λ» hRatio _ _

theorem kernel_optimal_iff (E : Finset (V × V)) (unknown fixed x : V → Bool)
    («λ» : ℝ) (hRatio : 0 < «λ») :
    KernelOptimal E unknown fixed ((«λ»-1)/(«λ»+1)) x ↔
      OriginalOptimal E unknown fixed «λ» (fill unknown fixed x) := by
  have hpos : 0 < 1+«λ» := by linarith
  constructor
  · intro hx
    refine ⟨fill_valid unknown fixed x, ?_⟩
    intro y hy
    have h := mul_le_mul_of_nonneg_left (hx y) (le_of_lt hpos)
    rw [original_kernel_scale E unknown fixed x «λ» hRatio,
      original_kernel_scale E unknown fixed y «λ» hRatio, fill_of_valid unknown fixed y hy] at h
    linarith
  · rintro ⟨hvalid,hx⟩
    intro y
    have h := hx (fill unknown fixed y) (fill_valid unknown fixed y)
    have heqx := original_kernel_scale E unknown fixed x «λ» hRatio
    have heqy := original_kernel_scale E unknown fixed y «λ» hRatio
    apply (mul_le_mul_iff_right₀ hpos).mp
    rw [heqx, heqy]
    linarith

/-- Every optimum of the original problem occurs in the kernel, with the same unknown labels. -/
theorem original_optimal_lift (E : Finset (V × V)) (unknown fixed x : V → Bool)
    («λ» : ℝ) (hRatio : 0 < «λ») (hx : OriginalOptimal E unknown fixed «λ» x) :
    ∃ y : V → Bool, KernelOptimal E unknown fixed ((«λ»-1)/(«λ»+1)) y ∧
      fill unknown fixed y = x := by
  refine ⟨x, ?_, fill_of_valid unknown fixed x hx.1⟩
  rw [kernel_optimal_iff E unknown fixed x «λ» hRatio,
    fill_of_valid unknown fixed x hx.1]
  exact hx

/-- The scan uses the same sum for all incident directions. -/
theorem leave_one_out {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι) (hv : v ∈ s)
    (f : ι → ℝ) (a b θ : ℝ) :
    (a + b*θ + ∑ i ∈ s, f i) - f v = a + b*θ + ∑ i ∈ s.erase v, f i := by
  have h := Finset.sum_erase_add s f hv
  linarith

end FiniteInput
end UnknownThresholds
