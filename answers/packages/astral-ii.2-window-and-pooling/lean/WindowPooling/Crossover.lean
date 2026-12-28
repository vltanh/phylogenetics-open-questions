module
public import WindowPooling.CopyLaw

@[expose] public section
namespace WindowPoolingProof
open WindowPooling Filter

lemma dependence_finite (L : ℕ) (hmin : 1 ≤ L) (hmax : L ≤ 15) :
    poolSlope L ≤ gamma (2*L) ∧
    2 * gamma L^2 < ((poolSlope L+gamma (2*L))/2)^2 * (1+gamma L^2/2) := by
  rw [pooling_fraction,clean_response,clean_response]
  interval_cases L <;> decide +kernel

lemma strict_advantage (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hbc : b ≤ c) :
    StrictMonoOn (fun ρ => advantage ρ a b c) (Set.Ici 0) := by
  intro x hx y _ hxy
  have hx' : 0 ≤ x := hx
  have hp : 0 < (1-x)*b+x*c := by nlinarith
  have hp' : (1-x)*b+x*c ≤ (1-y)*b+y*c := by nlinarith
  unfold advantage
  rw [sub_lt_sub_iff_right]
  have h1 : (1-x)*b+x*c ≤ (1-y)*b+y*c := hp'
  calc
    _ < ((1-x)*b+x*c)^2 * (1+y*a^2) :=
      mul_lt_mul_of_pos_left (by nlinarith [mul_pos (sub_pos.mpr hxy) (sq_pos_of_pos ha)])
        (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le h1 2) (by have := hx'.trans hxy.le; positivity)

lemma reference_strict (L : ℕ) (hmin : 1 ≤ L) (hmax : L ≤ 15) :
    StrictMonoOn (referenceAdvantage L) (Set.Ici 0) := by
  obtain ⟨ha,hb,_⟩ := finite_comparisons L hmin hmax
  exact strict_advantage _ _ _ (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast (dependence_finite L hmin hmax).1)

lemma reference_half (L : ℕ) (hmin : 1 ≤ L) (hmax : L ≤ 15) :
    0 < referenceAdvantage L (1/2) := by
  have h : 2*(gamma L:ℝ)^2 <
      (((poolSlope L:ℝ)+gamma (2*L))/2)^2 * (1+(gamma L:ℝ)^2/2) := by
    exact_mod_cast (dependence_finite L hmin hmax).2
  unfold referenceAdvantage advantage
  linarith

lemma reference_zero (L : ℕ) (hmin : 1 ≤ L) (hmax : L ≤ 15) :
    (0 < referenceAdvantage L 0 ↔ L ≤ 6) ∧ (referenceAdvantage L 0 < 0 ↔ 7 ≤ L) := by
  obtain ⟨_,_,hu,hv⟩ := finite_comparisons L hmin hmax
  simp only [referenceAdvantage,advantage,sub_zero,one_mul,zero_mul,add_zero,mul_one,
    sub_pos,sub_neg]
  constructor
  · exact_mod_cast hu
  · exact_mod_cast hv

lemma reference_root (L : ℕ) (hmin : 7 ≤ L) (hmax : L ≤ 15) :
    ∃ x ∈ Set.Ioo (0:ℝ) (1/2), referenceAdvantage L x = 0 ∧
    ∀ ρ ∈ Set.Icc (0:ℝ) 1, (0 < referenceAdvantage L ρ ↔ x < ρ) ∧
      (referenceAdvantage L ρ < 0 ↔ ρ < x) := by
  have hmin' : 1 ≤ L := by omega
  have hlo := (reference_zero L hmin' hmax).2.mpr hmin
  have hhi := reference_half L hmin' hmax
  have hc : Continuous (referenceAdvantage L) := by
    unfold referenceAdvantage advantage
    fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1/2 by norm_num) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hlo.le,hhi.le⟩)
  have hst := reference_strict L hmin' hmax
  have hxp : x ∈ Set.Ici (0:ℝ) := hx.1
  have h0 : (0:ℝ) ∈ Set.Ici (0:ℝ) := le_rfl
  have hh : (1/2:ℝ) ∈ Set.Ici (0:ℝ) := by norm_num
  refine ⟨x,⟨(hst.lt_iff_lt h0 hxp).mp (by rwa [he]),
    (hst.lt_iff_lt hxp hh).mp (by rwa [he])⟩,he,?_⟩
  intro ρ hρ
  have hρ' : ρ ∈ Set.Ici (0:ℝ) := hρ.1
  exact ⟨by simpa [he] using hst.lt_iff_lt hxp hρ',by simpa [he] using hst.lt_iff_lt hρ' hxp⟩

lemma finite_improvement (L : ℕ) (hmin : 1 ≤ L) (hmax : L ≤ 15) :
    gamma L < poolSlope L := by
  rw [pooling_fraction,clean_response]
  interval_cases L <;> decide +kernel

lemma single_region_separate (θ ρ r : ℝ) :
    (∑ i, ∑ j, separateLaw θ ρ r i j *
      (((if i = 0 then 1 else 0)+(if j = 0 then 1 else 0))/2)) =
      response (θ*r) 0 0 := by
  norm_num [separateLaw,labels,response,Fin.sum_univ_three]
  ring

lemma single_region_better (L : ℕ) (hmin : 1 ≤ L) (hmax : L ≤ 15)
    (θ ρ : ℝ) (hθ : θ ∈ Set.Ioc (0:ℝ) 1) (hρ : ρ ∈ Set.Icc (0:ℝ) 1) :
    (∑ i, ∑ j, separateLaw θ ρ (gamma L) i j *
      (((if i = 0 then 1 else 0)+(if j = 0 then 1 else 0))/2)) <
      poolLaw θ ρ (gamma (2*L)) (thirdWin L) 0 := by
  rw [single_region_separate,pooled_expansion]
  have hc : copySlope ρ (gamma (2*L)) (thirdWin L) =
      (1-ρ)*(poolSlope L:ℝ) + ρ*(gamma (2*L):ℝ) := by
    simp [copySlope,poolSlope]
  have h₁ : (gamma L:ℝ) < poolSlope L := by exact_mod_cast finite_improvement L hmin hmax
  have h₂ : (poolSlope L:ℝ) ≤ gamma (2*L) := by exact_mod_cast (dependence_finite L hmin hmax).1
  have hge : (poolSlope L:ℝ) ≤ copySlope ρ (gamma (2*L)) (thirdWin L) := by
    rw [hc]
    linarith [mul_nonneg hρ.1 (sub_nonneg.mpr h₂)]
  have hle : copySlope ρ (gamma (2*L)) (thirdWin L) ≤ (gamma (2*L):ℝ) := by
    rw [hc]
    linarith [mul_nonneg (sub_nonneg.mpr hρ.2) (sub_nonneg.mpr h₂)]
  have hh := mul_lt_mul_of_pos_left (lt_of_lt_of_le (h₁.trans_le hge)
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hle) hθ.1.le))) hθ.1
  simp only [response,ite_true]
  linarith

end WindowPoolingProof
