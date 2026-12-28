module
public import WindowPooling.Crossover

@[expose] public section
namespace WindowPoolingProof
open WindowPooling Filter

lemma doubled_growth : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
  tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id

lemma clean_limit : Tendsto (fun n => (gamma n:ℝ)) atTop (nhds 1) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 507/512)
    (by norm_num)
  have hwin : Tendsto (fun n => 1 - (cleanWin n:ℝ)) atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => 2 * (507/512:ℝ)^n) atTop (nhds 0) by
        simpa using hpow.const_mul 2)
    · intro n
      dsimp only
      exact_mod_cast (clean_tail n).1
    intro n
    dsimp only
    simpa using Rat.cast_le (K := ℝ) |>.mpr (clean_tail n).2
  have h : Tendsto (fun n => (cleanWin n:ℝ)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds (x := (1:ℝ)) |>.sub hwin
  have ht := ((h.const_mul 3).sub_const 1).div_const 2
  norm_num [gamma] at ht ⊢
  exact ht

lemma third_limit : Tendsto (fun n => (thirdWin n:ℝ)) atTop (nhds 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ (507/512)*(515/512)) (by norm_num))
  · intro n
    dsimp only
    exact_mod_cast (third_tail n).1
  intro n
  dsimp only
  simpa using Rat.cast_le (K := ℝ) |>.mpr (third_tail n).2

lemma slope_limit : Tendsto (fun n => (poolSlope n:ℝ)) atTop (nhds 1) := by
  have h := (((clean_limit.comp doubled_growth).const_mul 2).add_const 1).div_const 3
  have ht := h.sub third_limit
  norm_num [Function.comp_def,poolSlope] at ht ⊢
  exact ht

lemma dependence_limit (ρ : ℝ) :
    Tendsto (fun n => referenceAdvantage n ρ) atTop (nhds (ρ-1)) := by
  have h₁ := ((slope_limit.const_mul (1-ρ)).add ((clean_limit.comp doubled_growth).const_mul ρ)).pow 2
  have h₂ := ((clean_limit.pow 2).const_mul ρ).const_add 1
  have h := (h₁.mul h₂).sub ((clean_limit.pow 2).const_mul 2)
  rw [show ((1-ρ)*1+ρ*1)^2*(1+ρ*1^2)-2*1^2 = ρ-1 by ring] at h
  exact h

lemma eventual_split (g z : ℕ → ℝ)
    (hg : Tendsto g atTop (nhds 1)) (hz : Tendsto z atTop (nhds 0)) :
    ∀ᶠ L in atTop, (2*g (2*L)+1)/3 - z L < Real.sqrt 2 * g L := by
  have h := ((((hg.comp doubled_growth).const_mul 2).add_const 1).div_const 3).sub hz
  exact h.eventually_lt (hg.const_mul (Real.sqrt 2)) (by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg 2])

lemma window_tendsto (w : ℕ → ℝ) (L : ℕ → ℕ)
    (H rare f D : ℝ) (hf : 0 < f)
    (hw : Tendsto w atTop (nhds 0)) (hL : Tendsto L atTop atTop) :
    Tendsto (fun k => windowError (w k) H rare f D (L k)) atTop (nhds rare) := by
  have h : Tendsto (fun k => (L k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
  have hn : -(f^2 * Real.exp (-(8*D/3))/8) < 0 := neg_neg_of_pos (by positivity)
  have he := Real.tendsto_exp_atBot.comp (h.atTop_mul_const_of_neg hn)
  have ht := ((hw.mul_const H).add_const rare).add (he.const_mul 12)
  simp only [zero_mul,zero_add,mul_zero,add_zero,Function.comp_def] at ht
  apply ht.congr'
  exact Eventually.of_forall fun n => by unfold windowError; ring_nf

open MeasureTheory

lemma monotone_cone (μ : Measure (Vote → ℝ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] :
    StrictMono (fun v : ℝ => μ.real {z | max (z 1) (z 2) - z 0 < v}) := by
  intro a b hab
  let gap (z : Vote → ℝ) := max (z 1) (z 2) - z 0
  let A := {z | gap z < a}
  let U := {z | a < gap z ∧ gap z < b}
  have hc : Continuous gap := by unfold gap; fun_prop
  have ho : IsOpen U := (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have hne : U.Nonempty := by
    refine ⟨fun i => if i = 0 then 0 else (a+b)/2,?_⟩
    simp [U,gap]
    constructor <;> linarith
  have hp : 0 < μ.real U := ENNReal.toReal_pos (ne_of_gt (ho.measure_pos μ hne)) (by finiteness)
  have hd : Disjoint A U := Set.disjoint_left.mpr fun _ h h' => lt_asymm h h'.1
  have hsub : A ∪ U ⊆ {z | gap z < b} :=
    fun _ h => h.elim (fun hx => lt_trans hx hab) (fun hx => hx.2)
  have hh := measureReal_mono (μ := μ) hsub
  rw [measureReal_union hd ho.measurableSet] at hh
  exact (lt_add_of_pos_right _ hp).trans_le hh

lemma scaled_gap (h ρ r z : ℝ) :
    Tendsto (fun M : ℕ => Real.sqrt M *
      (poolLaw (h/Real.sqrt M) ρ r z 0 - poolLaw (h/Real.sqrt M) ρ r z 1))
      atTop (nhds (h*copySlope ρ r z)) := by
  have hg : Tendsto (fun M : ℕ => Real.sqrt M) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have ht := (((hg.const_div_atTop h).const_mul (r-copySlope ρ r z)).const_add
    (copySlope ρ r z)).const_mul h
  simp only [mul_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with M hm
  rw [exact_gap]
  have hs : 0 < Real.sqrt M := by positivity
  field_simp

end WindowPoolingProof
