module
public import GuideDuration.Modal
public import GuideDuration.Paths

@[expose] public noncomputable section
namespace GuideDuration
open scoped BigOperators
open Choice

lemma retained_mean (burn samples : ℕ) (positive : 0 < samples) (r : ℚ) (f : Law) :
    (∑ path, historyWeight exampleLaw r path * retained burn samples path f) =
      samples * ((∑ i, exampleLaw i * f i) +
        residual burn samples r * (f worst - ∑ i, exampleLaw i * f i)) := by
  unfold retained residual
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [history_marginal exampleLaw law_example,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_mul]
  have ne : (samples : ℚ) ≠ 0 := by positivity
  field_simp

theorem residual_lower (burn samples : ℕ) (positive : 0 < samples)
    (r : ℚ) (lo : 0 ≤ r) (hi : r ≤ 1) :
    1 - ((burn + samples : ℕ) : ℚ) * r ≤ residual burn samples r := by
  rw [residual,le_div_iff₀ (by positivity : (0:ℚ) < samples),mul_comm]
  conv_lhs => rw [← nsmul_eq_mul, ← Fintype.card_fin samples,
    ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro j _
  have h := one_add_mul_le_pow (show (-2:ℚ) ≤ -r by linarith) (burn + j.val + 1)
  have e : ((burn + j.val + 1 : ℕ) : ℚ) ≤ ((burn + samples : ℕ) : ℚ) := by
    exact_mod_cast (show burn + j.val + 1 ≤ burn + samples by omega)
  simp only [Finset.card_univ,Fintype.card_fin,sub_eq_add_neg]
  linarith only [h,mul_le_mul_of_nonneg_right e lo]

lemma residual_one (burn samples : ℕ) : residual burn samples 1 = 0 := by
  simp [residual]

end GuideDuration
