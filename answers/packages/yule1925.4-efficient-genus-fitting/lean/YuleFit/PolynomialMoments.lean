module
public import YuleFit.ScoreLawMoments
@[expose] public noncomputable section
namespace YuleFit
open scoped BigOperators
open MeasureTheory

lemma geometric_shifted_power_summable (a : ℝ) (ha : 0<a) (hb : a<1) (m : ℕ) :
    Summable (fun k : ℕ => (k+1:ℝ)^m*(1-a)^k) := by
  have hn : ‖1-a‖<1 := by rw [Real.norm_of_nonneg (sub_pos.mpr hb).le]; linarith
  have h := summable_pow_mul_geometric_of_norm_lt_one m hn
  have shifted := (h.comp_injective Nat.succ_injective).div_const (1-a)
  convert shifted using 1
  ext k
  simp only [Function.comp_def,Nat.cast_succ,pow_succ]
  field_simp [(sub_pos.mpr hb).ne']

lemma probability_polynomial_moment_summable (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (m : ℕ) :
    Summable (fun k : ℕ => prob a θ k*(k+1:ℝ)^m) := by
  obtain ⟨C,hC,bC⟩ := prob_envelope a θ ha hb hθ
  apply Summable.of_norm_bounded ((geometric_shifted_power_summable a ha hb m).mul_left C)
  intro k
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0≤(k+1:ℝ)^m)]
  calc ‖prob a θ k‖*(k+1:ℝ)^m ≤ (C*(1-a)^k)*(k+1:ℝ)^m :=
         mul_le_mul_of_nonneg_right (bC k) (by positivity)
       _ = C*((k+1:ℝ)^m*(1-a)^k) := by ring

lemma polynomial_size_integrable (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (m : ℕ) :
    Integrable (fun k : ℕ => (k+1:ℝ)^m) (genusPMF a θ ha hb hθ).toMeasure := by
  apply genus_integrable_of_summable
  convert probability_polynomial_moment_summable a θ ha hb hθ m using 1
  ext k
  rw [Real.norm_of_nonneg (by positivity : 0≤(k+1:ℝ)^m)]

end YuleFit
