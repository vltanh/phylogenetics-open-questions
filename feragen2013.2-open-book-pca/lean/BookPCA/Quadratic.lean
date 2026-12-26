import BookPCA.Cells

noncomputable section
open scoped BigOperators
namespace BookPCA

/-- The intercept quadratic is strictly convex whenever A is positive. -/
theorem quadratic_completion (M : Moments) (b s : ℝ) (ha : A M s ≠ 0) :
    quadratic M b s = (A M s * C M s - B M s ^ 2) / (A M s * denom s) +
      (A M s / denom s) * (b - B M s / A M s) ^ 2 := by
  have hd := ne_of_gt (denom_pos s)
  unfold quadratic
  field_simp
  <;> ring

theorem quadratic_center_min (M : Moments) (s b : ℝ) (ha : 0 < A M s) :
    quadratic M (B M s / A M s) s ≤ quadratic M b s := by
  rw [quadratic_completion M _ _ (ne_of_gt ha), quadratic_completion M _ _ (ne_of_gt ha)]
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (le_of_lt ha) (le_of_lt (denom_pos s))) (sq_nonneg _))

theorem quadratic_order (M : Moments) (s u v : ℝ) (ha : 0 < A M s)
    (h : (B M s / A M s ≤ u ∧ u ≤ v) ∨ (v ≤ u ∧ u ≤ B M s / A M s)) :
    quadratic M u s ≤ quadratic M v s := by
  rw [quadratic_completion M _ _ (ne_of_gt ha), quadratic_completion M _ _ (ne_of_gt ha)]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (le_of_lt ha) (le_of_lt (denom_pos s)))
  rcases h with ⟨hc, huv⟩ | ⟨hvu, hc⟩
  · nlinarith [mul_nonneg (show 0 ≤ v - u by linarith)
      (show 0 ≤ v + u - 2 * (B M s / A M s) by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ u - v by linarith)
      (show 0 ≤ 2 * (B M s / A M s) - u - v by linarith)]

/-- On a nonempty closed interval cut out by finitely many affine bounds, the
minimum is either the unconstrained center or an attained bound. -/
theorem finite_interval_quadratic {T : Type*} (L U : Finset T) (f : T → ℝ)
    (M : Moments) (s b : ℝ) (ha : 0 < A M s) (hb : IntervalFeasible L U f b) :
    ∃ u : ℝ, (u = B M s / A M s ∨ ∃ t ∈ L ∪ U, u = f t) ∧
      IntervalFeasible L U f u ∧ ∀ v, IntervalFeasible L U f v → quadratic M u s ≤ quadratic M v s := by
  classical
  let c := B M s / A M s
  by_cases hl : ∀ t ∈ L, f t ≤ c
  · by_cases hu : ∀ t ∈ U, c ≤ f t
    · exact ⟨c, Or.inl rfl, ⟨hl, hu⟩, fun v _ => quadratic_center_min M s v ha⟩
    · push_neg at hu
      obtain ⟨t, ht, htc⟩ := hu
      obtain ⟨u, hu, hmin⟩ := U.exists_min_image f ⟨t, ht⟩
      have huc : f u ≤ c := le_trans (hmin t ht) (le_of_lt htc)
      have hfeas : IntervalFeasible L U f (f u) :=
        ⟨fun v hv => (hb.1 v hv).trans (hb.2 u hu), hmin⟩
      refine ⟨f u, Or.inr ⟨u, Finset.mem_union_right L hu, rfl⟩, hfeas, ?_⟩
      intro v hv
      exact quadratic_order M s (f u) v ha (Or.inr ⟨hv.2 u hu, huc⟩)
  · push_neg at hl
    obtain ⟨t, ht, htc⟩ := hl
    obtain ⟨u, hu, hmax⟩ := L.exists_max_image f ⟨t, ht⟩
    have hcu : c ≤ f u := le_trans (le_of_lt htc) (hmax t ht)
    have hfeas : IntervalFeasible L U f (f u) :=
      ⟨hmax, fun v hv => (hb.1 u hu).trans (hb.2 v hv)⟩
    refine ⟨f u, Or.inr ⟨u, Finset.mem_union_left U hu, rfl⟩, hfeas, ?_⟩
    intro v hv
    exact quadratic_order M s (f u) v ha (Or.inl ⟨hcu, hv.1 u hu⟩)

variable {I K : Type*} [Fintype I] [DecidableEq K]

/-- Concrete finite intercept reduction for the metric loss, including empty
lower/upper families and coincident boundary lines. -/
theorem intercept_branch_reduction (D : Sample I K) (j k : K) (g : I → Side) (b s : ℝ)
    (hD : Nonnegative D) (hW : 0 < ∑ i, D.weight i) (hs : 0 < s)
    (hg : ValidRegime D j k g b s) :
    ∃ br : Branch I,
      ValidRegime D j k g (branchIntercept D (moments D g) br s) s ∧
      ∀ b', ValidRegime D j k g b' s →
        crossingLoss D j k (branchIntercept D (moments D g) br s) s ≤ crossingLoss D j k b' s := by
  classical
  obtain ⟨hp, hb⟩ := (regime_interval D j k g b s).mp hg
  obtain ⟨u, hu, huf, hum⟩ := finite_interval_quadratic
    (lowerTags D j k g) (upperTags D j k g) (fun t => lineValue D t s)
    (moments D g) s b (A_positive D g hD.2 hW s hs) hb
  have hvalid : ValidRegime D j k g u s := (regime_interval D j k g u s).mpr ⟨hp, huf⟩
  have hleast : ∀ b', ValidRegime D j k g b' s → crossingLoss D j k u s ≤ crossingLoss D j k b' s := by
    intro b' hb'
    rw [regime_quadratic D j k u s g hD.1 (le_of_lt hs) hvalid,
      regime_quadratic D j k b' s g hD.1 (le_of_lt hs) hb']
    exact hum b' ((regime_interval D j k g b' s).mp hb').2
  rcases hu with hu | ⟨t, _, hu⟩
  · exact ⟨.stationary, by simpa [branchIntercept, hu] using hvalid,
      by simpa [branchIntercept, hu] using hleast⟩
  · exact ⟨.boundary t, by simpa [branchIntercept, hu] using hvalid,
      by simpa [branchIntercept, hu] using hleast⟩

end BookPCA
end
