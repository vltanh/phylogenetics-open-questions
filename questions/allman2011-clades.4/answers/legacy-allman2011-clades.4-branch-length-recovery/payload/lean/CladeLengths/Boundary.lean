import CladeLengths.RootProcess

namespace CladeLengths
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem bernoulli_total (x : ι → ℝ) : (∑ b, bernoulli x b) = 1 := by
  unfold bernoulli
  rw [← Fintype.prod_sum (fun (i : ι) (z : Bool) => if z then x i else 1 - x i)]
  simp

theorem bernoulli_nonneg (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (b : ι → Bool) :
    0 ≤ bernoulli x b := by
  unfold bernoulli
  apply prod_nonneg
  intro i _
  cases b i
  · exact sub_nonneg.mpr (hx i).2
  · exact (hx i).1

theorem bernoulli_moment (x : ι → ℝ) (i : ι) : moment (bernoulli x) i = x i := by
  let f : ι → Bool → ℝ := fun j z =>
    if j = i then (if z then x j else 0) else (if z then x j else 1 - x j)
  have event (b : ι → Bool) : (if b i then bernoulli x b else 0) = ∏ j, f j (b j) := by
    cases hbi : b i
    · simp only [hbi, Bool.false_eq_true, ↓reduceIte]
      symm
      apply prod_eq_zero (mem_univ i)
      simp [f, hbi]
    · simp only [hbi, ↓reduceIte]
      unfold bernoulli
      apply prod_congr rfl
      intro j _
      by_cases hji : j = i
      · subst j
        simp [f, hbi]
      · simp [f, hji]
  unfold moment
  simp_rw [event]
  rw [← Fintype.prod_sum]
  have factors (j : ι) : (∑ z : Bool, f j z) = if j = i then x j else 1 := by
    by_cases hji : j = i <;> simp [f, hji]
  simp_rw [factors]
  simp

theorem positive_reweighting_zero_iff {β : Type*} [Fintype β]
    (w p : β → ℝ) (hw : ∀ b, 0 < w b) (hp : ∀ b, 0 ≤ p b) :
    (∑ b, w b * p b) = 0 ↔ (∑ b, p b) = 0 := by
  constructor
  · intro h
    have each := (sum_eq_zero_iff_of_nonneg (fun b _ => mul_nonneg (hw b).le (hp b))).mp h
    apply sum_eq_zero
    intro b _
    exact (mul_eq_zero.mp (each b (mem_univ _))).resolve_left (ne_of_gt (hw b))
  · intro h
    have each := (sum_eq_zero_iff_of_nonneg (fun b _ => hp b)).mp h
    apply sum_eq_zero
    intro b _
    rw [each b (mem_univ _), mul_zero]

theorem weighted_normalizer_pos (w : (ι → Bool) → ℝ) (hw : ∀ b, 0 < w b)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : 0 < weightedNormalizer w x := by
  have hp := bernoulli_nonneg x hx
  have hn : 0 ≤ weightedNormalizer w x := sum_nonneg (fun b _ => mul_nonneg (hw b).le (hp b))
  have hz : weightedNormalizer w x ≠ 0 := by
    intro h
    have h0 := (positive_reweighting_zero_iff w (bernoulli x) hw hp).mp h
    rw [bernoulli_total] at h0
    norm_num at h0
  exact lt_of_le_of_ne hn (Ne.symm hz)

theorem weighted_mean_zero_iff (w : (ι → Bool) → ℝ) (hw : ∀ b, 0 < w b)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (i : ι) :
    weightedMean w x i = 0 ↔ x i = 0 := by
  have hp (b : ι → Bool) : 0 ≤ (if b i then bernoulli x b else 0) := by
    cases b i <;> simp [bernoulli_nonneg x hx]
  have he := positive_reweighting_zero_iff w
    (fun b => if b i then bernoulli x b else 0) hw hp
  simp only [mul_ite, mul_zero] at he
  have hm : (∑ b, if b i then bernoulli x b else 0) = x i := bernoulli_moment x i
  rw [hm] at he
  unfold weightedMean
  rw [div_eq_zero_iff]
  simp only [ne_of_gt (weighted_normalizer_pos w hw x hx), or_false]
  exact he

theorem weighted_mean_one_iff (w : (ι → Bool) → ℝ) (hw : ∀ b, 0 < w b)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (i : ι) :
    weightedMean w x i = 1 ↔ x i = 1 := by
  have hp (b : ι → Bool) : 0 ≤ (if b i then 0 else bernoulli x b) := by
    cases b i <;> simp [bernoulli_nonneg x hx]
  have he := positive_reweighting_zero_iff w
    (fun b => if b i then 0 else bernoulli x b) hw hp
  simp only [mul_ite, mul_zero] at he
  have hsum : (∑ b, if b i then 0 else bernoulli x b) = 1 - x i := by
    rw [← bernoulli_total x, ← bernoulli_moment x i, moment, ← sum_sub_distrib]
    apply sum_congr rfl
    intro b _
    cases b i <;> simp
  have hweighted : (∑ b, if b i then 0 else w b * bernoulli x b) =
      weightedNormalizer w x - (∑ b, if b i then w b * bernoulli x b else 0) := by
    unfold weightedNormalizer
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro b _
    cases b i <;> simp
  rw [hsum, hweighted] at he
  unfold weightedMean
  rw [div_eq_one_iff_eq (ne_of_gt (weighted_normalizer_pos w hw x hx))]
  constructor
  · intro h
    have h0 : weightedNormalizer w x - (∑ b, if b i then w b * bernoulli x b else 0) = 0 := by
      rw [h, sub_self]
    have := he.mp h0
    linarith
  · intro h
    have h0 := he.mpr (by rw [h]; ring)
    linarith

end CladeLengths
