module

public import RateThreshold.Rates

@[expose] public section

set_option autoImplicit false

namespace RateThreshold

theorem finite_mixture_separation {ι : Type*} (I : Finset ι) (w z y : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hz : ∀ i ∈ I, 0 < z i ∧ z i < 1)
    (hy : ∀ i ∈ I, 0 ≤ y i ∧ y i ≤ z i)
    (hpos : ∃ i ∈ I, 0 < w i) :
    (∑ i ∈ I, w i * falseWeight ((z i)^3) (y i)) <
        (∑ i ∈ I, w i * pendantWeight ((z i)^3) (y i))/3 ∧
      (∑ i ∈ I, w i * pendantWeight ((z i)^3) (y i))/3 <
        ∑ i ∈ I, w i * trueWeight ((z i)^3) (y i) := by
  have hsep : ∀ i ∈ I,
      falseWeight ((z i)^3) (y i) < pendantWeight ((z i)^3) (y i)/3 ∧
      pendantWeight ((z i)^3) (y i)/3 < trueWeight ((z i)^3) (y i) := by
    intro i hi
    exact separation (hz i hi).1 (hz i hi).2 (hy i hi).1 (hy i hi).2
  have hfalse : (∑ i ∈ I, w i * falseWeight ((z i)^3) (y i)) <
      ∑ i ∈ I, w i * (pendantWeight ((z i)^3) (y i)/3) := by
    apply Finset.sum_lt_sum
    · intro i hi
      exact mul_le_mul_of_nonneg_left (le_of_lt (hsep i hi).1) (hw i hi)
    · obtain ⟨i,hi,hiw⟩ := hpos
      exact ⟨i,hi,mul_lt_mul_of_pos_left (hsep i hi).1 hiw⟩
  have htrue : (∑ i ∈ I, w i * (pendantWeight ((z i)^3) (y i)/3)) <
      ∑ i ∈ I, w i * trueWeight ((z i)^3) (y i) := by
    apply Finset.sum_lt_sum
    · intro i hi
      exact mul_le_mul_of_nonneg_left (le_of_lt (hsep i hi).2) (hw i hi)
    · obtain ⟨i,hi,hiw⟩ := hpos
      exact ⟨i,hi,mul_lt_mul_of_pos_left (hsep i hi).2 hiw⟩
  have hsum : (∑ i ∈ I, w i * (pendantWeight ((z i)^3) (y i)/3)) =
      (1/3) * ∑ i ∈ I, w i * pendantWeight ((z i)^3) (y i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hsum] at hfalse htrue
  constructor <;> linarith

/-- The minimum in the source's trivial-weight rule commutes with these mixtures
because the same cross-pair candidate is minimizing in every component. -/
theorem finite_mixture_pendant {ι : Type*} (I : Finset ι) (w x y : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hx : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1)
    (hy : ∀ i ∈ I, y i ≤ 1) :
    min (∑ i ∈ I, w i * (tripletSame (x i) (y i) - rawTrue (x i) (y i)))
      (∑ i ∈ I, w i * (tripletCross (x i) (y i) - rawFalse (x i) (y i))) =
      ∑ i ∈ I, w i * pendantWeight (x i) (y i) := by
  simp_rw [triplet_cross_formula, triplet_same_formula]
  apply min_eq_right
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  have h₁ : 0 ≤ 1-(x i)^2 := by obtain ⟨h,h'⟩ := hx i hi; nlinarith
  have h₂ : 0 ≤ 1-y i := sub_nonneg.mpr (hy i hi)
  have h₃ : 0 ≤ 3*(x i)^2*(1-(x i)^2)*(1-y i)/8 := by positivity
  linarith

theorem robust_threshold {p f d phat fhat dhat ε δ : ℝ}
    (hp : |phat-p| ≤ ε) (hf : |fhat-f| ≤ ε) (hd : |dhat-d| ≤ 2*ε)
    (hgapF : δ ≤ d/3-f) (hgapP : δ ≤ p-d/3) (hε : 5*ε/3 < δ) :
    fhat < dhat/3 ∧ dhat/3 < phat := by
  obtain ⟨hp₁,hp₂⟩ := abs_le.mp hp
  obtain ⟨hf₁,hf₂⟩ := abs_le.mp hf
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
  constructor <;> linarith

end RateThreshold
