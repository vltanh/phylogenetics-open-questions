import BookPCA.Defs

noncomputable section
open scoped BigOperators

namespace BookPCA

theorem denom_pos (s : ℝ) : 0 < denom s := by dsimp [denom]; nlinarith [sq_nonneg s]

theorem square_completion (δ y s t : ℝ) :
    (δ - t) ^ 2 + (y - s * t) ^ 2 = (s * δ - y) ^ 2 / denom s +
      denom s * (t - (δ + s * y) / denom s) ^ 2 := by
  have hd : denom s ≠ 0 := ne_of_gt (denom_pos s)
  dsimp [denom] at hd ⊢
  field_simp
  <;> ring

theorem euclidean_projection (δ y s : ℝ) :
    (δ - (δ + s * y) / denom s) ^ 2 +
      (y - s * ((δ + s * y) / denom s)) ^ 2 = (s * δ - y) ^ 2 / denom s ∧
    ∀ t, (s * δ - y) ^ 2 / denom s ≤ (δ - t) ^ 2 + (y - s * t) ^ 2 := by
  constructor
  · rw [square_completion]
    simp
  · intro t
    rw [square_completion]
    exact le_add_of_nonneg_right (mul_nonneg (le_of_lt (denom_pos s)) (sq_nonneg _))

/-- Right-branch foreign projection, including equality at the spine. -/
theorem foreign_right (δ y s : ℝ) (hy : 0 ≤ y) (hs : 0 ≤ s) (hδ : s * y ≤ δ) :
    (δ - (δ - s * y) / denom s) ^ 2 +
      (y + s * |(δ - s * y) / denom s|) ^ 2 = (s * δ + y) ^ 2 / denom s ∧
    ∀ t, (s * δ + y) ^ 2 / denom s ≤ (δ - t) ^ 2 + (y + s * |t|) ^ 2 := by
  have hq : 0 ≤ (δ - s * y) / denom s := div_nonneg (sub_nonneg.mpr hδ) (le_of_lt (denom_pos s))
  have he := euclidean_projection δ (-y) s
  constructor
  · rw [abs_of_nonneg hq]
    convert he.1 using 1 <;> ring
  · intro t
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg ht]
      convert he.2 t using 1 <;> ring
    · have ht' : t ≤ 0 := le_of_lt (lt_of_not_ge ht)
      rw [abs_of_nonpos ht']
      have hp : 0 ≤ δ + s * y := by nlinarith [mul_nonneg hs hy]
      have hprod := mul_nonpos_of_nonneg_of_nonpos hp ht'
      calc
        _ ≤ δ ^ 2 + y ^ 2 := by simpa only [sub_zero, mul_zero, sub_neg_eq_add, neg_sq] using he.2 0
        _ ≤ _ := by nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg s) (sq_nonneg t)]

theorem foreign_middle (δ y s : ℝ) (hlo : -(s * y) ≤ δ) (hhi : δ ≤ s * y) :
    ∀ t, δ ^ 2 + y ^ 2 ≤ (δ - t) ^ 2 + (y + s * |t|) ^ 2 := by
  intro t
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    have hp := mul_nonneg (sub_nonneg.mpr hhi) ht
    nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg s) (sq_nonneg t)]
  · have ht' : t ≤ 0 := le_of_lt (lt_of_not_ge ht)
    rw [abs_of_nonpos ht']
    have hp := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ δ + s * y by linarith) ht'
    nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg s) (sq_nonneg t)]

theorem foreign_projection_min (δ y s : ℝ) (hy : 0 ≤ y) (hs : 0 ≤ s) :
    (δ - foreignProjection δ y s) ^ 2 +
      (y + s * |foreignProjection δ y s|) ^ 2 = foreignResidual δ y s ∧
    ∀ t, foreignResidual δ y s ≤ (δ - t) ^ 2 + (y + s * |t|) ^ 2 := by
  by_cases hr : s * y ≤ δ
  · simpa [foreignProjection, foreignResidual, hr] using foreign_right δ y s hy hs hr
  · by_cases hl : δ ≤ -(s * y)
    · have h := foreign_right (-δ) y s hy hs (by linarith)
      have hq : (-δ - s * y) / denom s = -((δ + s * y) / denom s) := by ring
      constructor
      · dsimp [foreignProjection, foreignResidual]
        simp only [hr, hl, ↓reduceIte]
        rw [hq, abs_neg] at h
        convert h.1 using 1 <;> ring
      · intro t
        have ht := h.2 (-t)
        simp only [abs_neg] at ht
        simp only [foreignResidual, hr, hl, ↓reduceIte]
        convert ht using 1 <;> ring
    · constructor
      · simp [foreignProjection, foreignResidual, hr, hl]
      · simpa [foreignResidual, hr, hl] using
          foreign_middle δ y s (le_of_lt (lt_of_not_ge hl)) (le_of_lt (lt_of_not_ge hr))

variable {I K : Type*} [DecidableEq K]

/-- The formula is the attained squared distance to the actual book line. -/
theorem crossing_projection (D : Sample I K) (j k : K) (b s : ℝ)
    (hy : ∀ i, 0 ≤ D.y i) (hs : 0 ≤ s) (i : I) :
    pairCost D j k (b + projection D j k b s i)
      (s * projection D j k b s i) i = residual D j k b s i ∧
    ∀ t, residual D j k b s i ≤ pairCost D j k (b + t) (s * t) i := by
  by_cases hj : D.page i = j
  · have h := euclidean_projection (D.x i - b) (D.y i) s
    constructor
    · simp only [pairCost, projection, residual, hj, ↓reduceIte]
      convert h.1 using 1 <;> ring
    · intro t
      simp only [pairCost, residual, hj, ↓reduceIte]
      convert h.2 t using 1 <;> ring
  · by_cases hk : D.page i = k
    · have hkj : k ≠ j := fun h => hj (hk.trans h)
      have h := euclidean_projection (D.x i - b) (-D.y i) s
      constructor
      · simp only [pairCost, projection, residual, hj, hk, hkj, ↓reduceIte]
        convert h.1 using 1 <;> ring
      · intro t
        simp only [pairCost, residual, hj, hk, hkj, ↓reduceIte]
        convert h.2 t using 1 <;> ring
    · have h := foreign_projection_min (D.x i - b) (D.y i) s (hy i) hs
      constructor
      · simp only [pairCost, projection, residual, hj, hk, ↓reduceIte,
          abs_mul, abs_of_nonneg hs]
        convert h.1 using 1 <;> ring
      · intro t
        simp only [pairCost, residual, hj, hk, ↓reduceIte, abs_mul, abs_of_nonneg hs]
        convert h.2 t using 1 <;> ring

/-- A finite interval containing the projected parameters has exactly the same
least-squares value as the full line. This gives recoverable finite endpoints. -/
theorem finite_segment_recovery [Fintype I] (D : Sample I K) (j k : K) (b s : ℝ)
    (hy : ∀ i, 0 ≤ D.y i) (hs : 0 ≤ s) :
    ∃ lo hi : ℝ, lo ≤ hi ∧ ∀ i,
      (∀ t ∈ Set.Icc lo hi, residual D j k b s i ≤ pairCost D j k (b + t) (s * t) i) ∧
      ∃ t ∈ Set.Icc lo hi, pairCost D j k (b + t) (s * t) i = residual D j k b s i := by
  let R := ∑ i, |projection D j k b s i|
  have hR : 0 ≤ R := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  refine ⟨-R, R, by linarith, ?_⟩
  intro i
  have hp : |projection D j k b s i| ≤ R :=
    Finset.single_le_sum (fun t _ => abs_nonneg (projection D j k b s t)) (Finset.mem_univ i)
  have hc := crossing_projection D j k b s hy hs i
  exact ⟨fun t _ => hc.2 t, projection D j k b s i, abs_le.mp hp, hc.1⟩

end BookPCA
end
