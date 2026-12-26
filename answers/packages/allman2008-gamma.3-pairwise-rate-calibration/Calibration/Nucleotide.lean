import Mathlib.Tactic

/-! Finite-alphabet identities for the reversible nucleotide tripod score. -/
namespace RateCalibration.Nucleotide

section Score
variable {α M : Type*} [Fintype α] [Fintype M]

/-- A product of three projections contracts against the third moment tensor. -/
theorem cubic_contraction (p : α → ℝ) (f : M → α → ℝ) (u v w : M → ℝ) :
    (∑ s, p s * ((∑ i, u i * f i s) * (∑ j, v j * f j s) * (∑ k, w k * f k s))) =
    ∑ i, ∑ j, ∑ k, u i * v j * w k * (∑ s, p s * (f i s * f j s * f k s)) := by
  have expand (U V W : M → ℝ) :
      (∑ i, U i) * (∑ j, V j) * (∑ k, W k) =
      ∑ i, ∑ j, ∑ k, U i * V j * W k := by
    have uv : (∑ i, U i) * (∑ j, V j) = ∑ i, ∑ j, U i * V j := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    rw [uv]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp_rw [expand]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- A centered observable with nonzero third moment witnesses a mixed
coefficient, even when every individual mode has zero third moment. -/
theorem exists_mixed (p : α → ℝ) (f : M → α → ℝ) (u : M → ℝ)
    (h : (∑ s, p s * (∑ i, u i * f i s)^3) ≠ 0) :
    ∃ i j k, (∑ s, p s * (f i s * f j s * f k s)) ≠ 0 := by
  classical
  by_contra! zero
  apply h
  simp_rw [pow_succ, pow_zero, one_mul]
  rw [cubic_contraction]
  simp [zero]

/-- Positive mixed-mode gaps give a strict gap in the observable score. -/
theorem square_weighted_gap (c a b : M → ℝ) (h : ∀ i, b i < a i)
    (witness : ∃ i, c i ≠ 0) :
    (∑ i, c i ^ 2 * b i) < ∑ i, c i ^ 2 * a i := by
  obtain ⟨j, hj⟩ := witness
  apply Finset.sum_lt_sum
  · exact fun i _ => mul_le_mul_of_nonneg_left (h i).le (sq_nonneg _)
  · exact ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (h j) (sq_pos_of_ne_zero hj)⟩

/-- A centered single-state indicator supplies the witness for any mass
strictly between zero and one other than one half. -/
theorem indicator_skew (p : ℝ) :
    p * (1-p)^3 + (1-p) * (-p)^3 = p*(1-p)*(1-2*p) := by ring
end Score

/-- Under TN93 the three decays coalesce precisely on the equal-input locus. -/
theorem tn93_equal_input (pur pyr ar ay b : ℝ) (hp : pur ≠ 0) (hy : pyr ≠ 0)
    (total : pur+pyr=1) :
    (ar*pur+b*pyr=b ∧ ay*pyr+b*pur=b) ↔ ar=b ∧ ay=b := by
  constructor
  · rintro ⟨r,y⟩
    have sameR : (ar-b)*pur=0 := by linarith [congrArg (b * ·) total]
    have sameY : (ay-b)*pyr=0 := by linarith [congrArg (b * ·) total]
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp sameR).resolve_right hp),
           sub_eq_zero.mp ((mul_eq_zero.mp sameY).resolve_right hy)⟩
  · rintro ⟨r,y⟩
    rw [r,y]
    constructor <;> linarith [congrArg (b * ·) total]

/-- On nonuniform DNA at least one named TN93 contrast has nonzero skew.
The first is the purine/pyrimidine contrast and the others are within-class. -/
theorem tn93_has_skew (a c g t : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hg : 0 < g) (ht : 0 < t) (total : a+c+g+t=1)
    (nonuniform : ¬ (a=1/4 ∧ c=1/4 ∧ g=1/4 ∧ t=1/4)) :
    (a+g)*(c+t)*((c+t)-(a+g)) ≠ 0 ∨
    a*g*(g^2-a^2) ≠ 0 ∨ c*t*(t^2-c^2) ≠ 0 := by
  by_contra! zero
  obtain ⟨p,r,y⟩ := zero
  have bal := (mul_eq_zero.mp p).resolve_left (by positivity)
  have r₀ := (mul_eq_zero.mp r).resolve_left (by positivity)
  have y₀ := (mul_eq_zero.mp y).resolve_left (by positivity)
  have r₁ : (g-a)*(g+a)=0 := by linarith only [r₀]
  have y₁ : (t-c)*(t+c)=0 := by linarith only [y₀]
  have r₂ := (mul_eq_zero.mp r₁).resolve_right (by positivity)
  have y₂ := (mul_eq_zero.mp y₁).resolve_right (by positivity)
  apply nonuniform
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- In an eigenbasis, an injective pair-similarity curve preserves each
eigenspace, including multidimensional ones. -/
theorem unchanged_eigenspace {ι : Type*} (decay coeff : ι → ℝ) (curve : ℝ → ℝ)
    (r : ℝ) (inj : Function.Injective curve)
    (pair : ∀ i, coeff i * (curve (decay i) - curve r) = 0) :
    ∀ i, coeff i * (decay i - r) = 0 := by
  intro i
  rcases mul_eq_zero.mp (pair i) with h | h
  · simp [h]
  · simp [inj (sub_eq_zero.mp h)]

end RateCalibration.Nucleotide
