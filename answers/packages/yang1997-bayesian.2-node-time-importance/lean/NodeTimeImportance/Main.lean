import NodeTimeImportance.Defs

open MeasureTheory NodeTimeImportance
open scoped BigOperators ENNReal

namespace NodeTimeImportanceChallenge

private theorem weight_second (l p q : ℝ) : (l * p / q)^2 * q = (l * p)^2 / q := by
  by_cases h : q = 0
  · simp [h]
  · field_simp

private theorem density_second_at_prior (l p : ℝ) : (l * p)^2 / p = l^2 * p := by
  by_cases h : p = 0
  · simp [h]
  · field_simp

section Importance

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

theorem defensive_estimator (p g L : Ω → ℝ) (δ : ℝ)
    (hp : Density μ p) (hg : Density μ g) (hδ : δ ∈ Set.Ioo 0 1)
    (hL : Measurable L) (_hnonneg : ∀ᵐ x ∂μ, 0 ≤ L x)
    (_hfirst : Integrable (fun x => L x * p x) μ)
    (hsecond : Integrable (fun x => (L x)^2 * p x) μ) :
    let q := mix δ p g
    (∫ x, weight p L q x * q x ∂μ) = evidence μ p L ∧
    Integrable (fun x => (weight p L q x)^2 * q x) μ ∧
    (∫ x, (weight p L q x)^2 * q x ∂μ) ≤ (∫ x, (L x)^2 * p x ∂μ) / δ := by
  let q := mix δ p g
  change (∫ x, weight p L q x * q x ∂μ) = evidence μ p L ∧
    Integrable (fun x => (weight p L q x)^2 * q x) μ ∧
    (∫ x, (weight p L q x)^2 * q x ∂μ) ≤ (∫ x, (L x)^2 * p x ∂μ) / δ
  have hq : Measurable q :=
    (measurable_const.mul hp.1).add (measurable_const.mul hg.1)
  have hweight : Measurable (weight p L q) := (hL.mul hp.1).div hq
  have hfirst_eq : ∀ᵐ x ∂μ, weight p L q x * q x = L x * p x := by
    filter_upwards [hp.2.1, hg.2.1] with x hpx hgx
    by_cases hx : p x = 0
    · simp [weight, hx]
    · have hqp : 0 < q x :=
        add_pos_of_pos_of_nonneg (mul_pos hδ.1 (lt_of_le_of_ne hpx (Ne.symm hx)))
          (mul_nonneg (by linarith [hδ.2]) hgx)
      simp [weight, div_mul_cancel₀ _ hqp.ne']
  have hup : ∀ᵐ x ∂μ, ‖(weight p L q x)^2 * q x‖ ≤ (L x)^2 * p x / δ := by
    filter_upwards [hp.2.1, hg.2.1] with x hpx hgx
    have hd : 0 ≤ 1 - δ := by linarith [hδ.2]
    have hq' : δ * p x ≤ q x := le_add_of_nonneg_right (mul_nonneg hd hgx)
    have hqn : 0 ≤ q x := (mul_nonneg hδ.1.le hpx).trans hq'
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hqn)]
    change (L x * p x / q x)^2 * q x ≤ _
    rw [weight_second]
    by_cases hx : p x = 0
    · simp [hx]
    · have hqp : 0 < q x :=
        (mul_pos hδ.1 (lt_of_le_of_ne hpx (Ne.symm hx))).trans_le hq'
      apply (div_le_div_iff₀ hqp hδ.1).mpr
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (L x)) hpx) (sub_nonneg.mpr hq')]
  have hI : Integrable (fun x => (weight p L q x)^2 * q x) μ :=
    (hsecond.div_const δ).mono' ((hweight.pow_const 2).mul hq).aestronglyMeasurable hup
  refine ⟨integral_congr_ae hfirst_eq, hI, ?_⟩
  rw [← integral_div]
  exact integral_mono_ae hI (hsecond.div_const δ)
    (hup.mono fun x h => le_trans (Real.le_norm_self _) h)

private theorem reciprocal_mix (p g δ : ℝ) (hp : 0 < p) (hg : 0 < g)
    (hδ : δ ∈ Set.Ioo 0 1) :
    1 / (δ * p + (1 - δ) * g) ≤ δ / p + (1 - δ) / g := by
  let q := δ * p + (1 - δ) * g
  have hd : 0 < 1 - δ := by linarith [hδ.2]
  have hq : 0 < q := add_pos (mul_pos hδ.1 hp) (mul_pos hd hg)
  change 1 / q ≤ _
  have he : δ / p + (1 - δ) / g - 1 / q =
      δ * (1 - δ) * (p - g)^2 / (p * g * q) := by
    field_simp [hp.ne', hg.ne', hq.ne']
    dsimp only [q]
    ring
  exact sub_nonneg.mp (he.symm ▸ (div_nonneg
    (mul_nonneg (mul_nonneg hδ.1.le hd.le) (sq_nonneg _))
    (mul_nonneg (mul_nonneg hp.le hg.le) hq.le)))

theorem defensive_relative_variance (p g L : Ω → ℝ) (δ : ℝ)
    (hp : Density μ p) (hg : Density μ g) (hδ : δ ∈ Set.Ioo 0 1)
    (hL : Measurable L) (hnonneg : ∀ᵐ x ∂μ, 0 ≤ L x)
    (hZ : 0 < evidence μ p L)
    (hcover : ∀ᵐ x ∂μ, 0 < L x * p x → 0 < g x)
    (hp2 : Integrable (fun x => (L x)^2 * p x) μ)
    (hg2 : Integrable (fun x => (L x * p x)^2 / g x) μ) :
    relativeVariation μ p L (mix δ p g) ≤
      δ * relativeVariation μ p L p + (1 - δ) * relativeVariation μ p L g := by
  let q := mix δ p g
  have hL1 : Integrable (fun x => L x * p x) μ := by
    by_contra hc
    exact hZ.ne' (integral_undef hc)
  have hq2 : Integrable (fun x => (L x * p x)^2 / q x) μ := by
    have hh := (defensive_estimator μ p g L δ hp hg hδ hL hnonneg hL1 hp2).2.1
    simp only [weight, weight_second] at hh
    exact hh
  let A := fun x => (L x)^2 * p x
  let B := fun x => (L x * p x)^2 / g x
  have hdom : ∀ᵐ x ∂μ, (L x * p x)^2 / q x ≤ δ * A x + (1 - δ) * B x := by
    filter_upwards [hp.2.1, hg.2.1, hnonneg, hcover] with x hpx hgx hLx hc
    by_cases hz : L x * p x = 0
    · rw [show A x = 0 by
        dsimp [A]
        rw [pow_two, mul_assoc, hz, mul_zero]]
      simp [B, hz]
    · have hz' : 0 < L x * p x := lt_of_le_of_ne (mul_nonneg hLx hpx) (Ne.symm hz)
      have hp' : 0 < p x :=
        lt_of_le_of_ne hpx (fun h => hz (by simp [← h]))
      have he := mul_le_mul_of_nonneg_left (reciprocal_mix (p x) (g x) δ hp' (hc hz') hδ)
        (sq_nonneg (L x * p x))
      calc
        _ = (L x * p x)^2 * (1 / q x) := by ring
        _ ≤ (L x * p x)^2 * (δ / p x + (1 - δ) / g x) := he
        _ = _ := by
          simp only [mul_add, A, B]
          rw [show (L x * p x)^2 * (δ / p x) = δ * ((L x * p x)^2 / p x) by ring,
            density_second_at_prior]
          ring
  have hi := integral_mono_ae hq2 ((hp2.const_mul δ).add (hg2.const_mul (1 - δ))) hdom
  change (∫ x, (L x * p x)^2 / q x ∂μ) ≤
    ∫ x, δ * ((L x)^2 * p x) + (1 - δ) * ((L x * p x)^2 / g x) ∂μ at hi
  rw [integral_add (hp2.const_mul δ) (hg2.const_mul (1 - δ)), integral_const_mul,
    integral_const_mul] at hi
  unfold relativeVariation
  simp only [density_second_at_prior]
  have hpos : 0 < (evidence μ p L)^2 := sq_pos_of_pos hZ
  have hs := (div_le_div_iff_of_pos_right hpos).mpr hi
  calc
    _ ≤ (δ * (∫ x, (L x)^2 * p x ∂μ) +
          (1 - δ) * (∫ x, (L x * p x)^2 / g x ∂μ)) / (evidence μ p L)^2 - 1 :=
      sub_le_sub_right hs _
    _ = _ := by ring

end Importance

private theorem prod_lt_one_real {I : Type*} (s : Finset I) (f : I → ℝ)
    (hf : ∀ i ∈ s, 0 < f i ∧ f i < 1) (hs : s.Nonempty) : ∏ i ∈ s, f i < 1 := by
  have h : (∏ i ∈ s, f i) < ∏ _i ∈ s, (1 : ℝ) :=
    Finset.prod_lt_prod₀ (fun i hi => (hf i hi).1) (fun i hi => (hf i hi).2.le)
      (hs.imp fun i hi => ⟨hi, (hf i hi).2⟩)
  simpa only [Finset.prod_const_one] using h

private theorem ordered_mem_Ioo {d : ℕ} {v : Coordinates d} (hv : v ∈ cube d) (j : Fin d) :
    ordered v j ∈ Set.Ioo 0 1 := by
  unfold ordered
  exact ⟨Finset.prod_pos (fun i _ => (hv i).1),
    prod_lt_one_real _ v (fun i _ => hv i) ⟨j, by simp⟩⟩

private theorem ordered_factor {d : ℕ} (v : Coordinates d) (j : Fin d) :
    ordered v j = v j * (if h : j.val + 1 < d then ordered v ⟨j.val + 1, h⟩ else 1) := by
  let S := Finset.univ.filter (fun k : Fin d => j ≤ k)
  have hj : j ∈ S := by simp [S]
  change ∏ k ∈ S, v k = _
  rw [← Finset.prod_erase_mul S v hj, mul_comm]
  congr 1
  split
  · rename_i h
    unfold ordered
    congr 1
    ext k
    simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [Fin.le_iff_val_le_val, Fin.ne_iff_vne]
    omega
  · rename_i h
    have he : S.erase j = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Fin.le_iff_val_le_val, Fin.ne_iff_vne] at hk
      omega
    simp [he]

private theorem ordered_strictMono {d : ℕ} {v : Coordinates d} (hv : v ∈ cube d) :
    StrictMono (ordered v) := by
  intro i j hij
  let I := Finset.univ.filter (fun k : Fin d => i ≤ k)
  let J := Finset.univ.filter (fun k : Fin d => j ≤ k)
  have hsub : J ⊆ I := fun k hk => by
    have hjk : j ≤ k := (Finset.mem_filter.mp hk).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.le.trans hjk⟩
  have hi : i ∈ I \ J := by
    simp [I, J, not_le_of_gt hij]
  change (∏ k ∈ I, v k) < ∏ k ∈ J, v k
  rw [← Finset.prod_sdiff hsub]
  have hl : (∏ k ∈ I \ J, v k) < 1 :=
    prod_lt_one_real _ v (fun i _ => hv i) ⟨i, hi⟩
  have hp : 0 < ∏ k ∈ J, v k := (ordered_mem_Ioo hv j).1
  simpa only [one_mul] using mul_lt_mul_of_pos_right hl hp

theorem order_coordinates {d : ℕ} (quantile : ℝ → ℝ)
    (hmono : StrictMonoOn quantile (Set.Ioo 0 1))
    (hmap : Set.MapsTo quantile (Set.Ioo 0 1) (Set.Ioo 0 1)) :
    (∀ v ∈ cube d, ordered v ∈ chamber d ∧ ratios (ordered v) = v ∧
      times quantile v ∈ chamber d) ∧
    (∀ u ∈ chamber d, ratios u ∈ cube d ∧ ordered (ratios u) = u) := by
  constructor
  · intro v hv
    refine ⟨⟨ordered_mem_Ioo hv, ordered_strictMono hv⟩, ?_, ?_⟩
    · funext j
      unfold ratios
      rw [ordered_factor v j]
      split
      · exact mul_div_cancel_right₀ _ (ordered_mem_Ioo hv _).1.ne'
      · simp
    · exact ⟨fun j => hmap (ordered_mem_Ioo hv j),
        fun _ _ hij => hmono (ordered_mem_Ioo hv _) (ordered_mem_Ioo hv _)
          (ordered_strictMono hv hij)⟩
  · intro u hu
    have hI : u ∈ cube d := hu.1
    have hM : StrictMono u := hu.2
    refine ⟨?_, ?_⟩
    · intro j
      unfold ratios
      split
      · rename_i h
        have hp := (hI ⟨j.val + 1,h⟩).1
        exact ⟨div_pos (hI j).1 hp, (div_lt_one hp).2 (hM (by simp [Fin.lt_def]))⟩
      · simpa using hI j
    · funext j
      induction d with
      | zero => exact j.elim0
      | succ d _ =>
        induction j using Fin.reverseInduction with
        | last =>
          rw [ordered_factor, ratios]
          simp
        | cast i ih =>
          rw [ordered_factor, ratios]
          have h : i.castSucc.val + 1 < d + 1 := i.succ.isLt
          simp only [dite_eq_left h]
          change (u i.castSucc / u i.succ) * ordered (ratios u) i.succ = _
          rw [ih, div_mul_cancel₀ _ (hI i.succ).1.ne']

private theorem exponential_loss_scale (c x : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    c * (1 - Real.exp (-x)) ≤ 1 - Real.exp (-(c*x)) := by
  have h := convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (0 : ℝ)) hc0
    (sub_nonneg.mpr hc1) (show c + (1 - c) = 1 by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  rw [show c * -x = -(c*x) by ring] at h
  linarith

theorem clock_rate_ratio (birth rate t : ℝ) (hBirth : 0 < birth)
    (hRate : 0 < rate) (ht : 0 < t) :
    let gamma := (4 * rate) / birth
    let quotient := cherryTerm rate t / cherryTerm (birth / 4) t
    min 1 gamma ≤ quotient ∧ quotient ≤ max 1 gamma := by
  let γ := (4 * rate) / birth
  let x := birth * t
  have hγ : 0 < γ := div_pos (by positivity) hBirth
  have hx : 0 < x := mul_pos hBirth ht
  have hden : 0 < 1 - Real.exp (-x) := by
    have h : Real.exp (-x) < Real.exp 0 := Real.exp_lt_exp.mpr (neg_lt_zero.mpr hx)
    simpa using sub_pos.mpr (show Real.exp (-x) < 1 by simpa using h)
  have ht₁ : -(4 * rate * t) = -(γ*x) := by dsimp [γ,x]; field_simp
  have ht₂ : -(4 * (birth / 4) * t) = -x := by dsimp [x]; ring
  have hn (c : ℝ) (hc : 0 ≤ c) :
      min 1 c ≤ (1 - Real.exp (-(c*x))) / (1 - Real.exp (-x)) ∧
        (1 - Real.exp (-(c*x))) / (1 - Real.exp (-x)) ≤ max 1 c := by
    by_cases h : c ≤ 1
    · rw [min_eq_right h, max_eq_left h]
      refine ⟨(le_div_iff₀ hden).mpr (exponential_loss_scale c x hc h), ?_⟩
      apply (div_le_iff₀ hden).mpr
      rw [one_mul]
      have he : Real.exp (-x) ≤ Real.exp (-(c*x)) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_right h hx.le]
      linarith
    · have hc1 : 1 ≤ c := le_of_lt (lt_of_not_ge h)
      have hcp : 0 < c := zero_lt_one.trans_le hc1
      rw [min_eq_left hc1, max_eq_right hc1]
      constructor
      · apply (le_div_iff₀ hden).mpr
        rw [one_mul]
        have he : Real.exp (-(c*x)) ≤ Real.exp (-x) := by
          apply Real.exp_le_exp.mpr
          nlinarith only [mul_le_mul_of_nonneg_right hc1 hx.le]
        linarith
      · apply (div_le_iff₀ hden).mpr
        have he := exponential_loss_scale c⁻¹ (c*x) (inv_nonneg.mpr hc)
          (inv_le_one_of_one_le₀ hc1)
        have hh : c⁻¹ * (c*x) = x := by rw [← mul_assoc, inv_mul_cancel₀ hcp.ne', one_mul]
        rw [hh] at he
        have hs : (1 - Real.exp (-(c*x))) / c ≤ 1 - Real.exp (-x) := by
          simpa only [div_eq_mul_inv, mul_comm (1 - Real.exp (-(c*x)))] using he
        simpa only [mul_comm (1 - Real.exp (-x)) c] using (div_le_iff₀ hcp).mp hs
  change min 1 γ ≤ cherryTerm rate t / cherryTerm (birth / 4) t ∧
    cherryTerm rate t / cherryTerm (birth / 4) t ≤ max 1 γ
  simp only [cherryTerm, div_div_div_cancel_right₀ (by norm_num : (4:ℝ) ≠ 0)]
  have ht₁' : -4 * rate * t = -(γ*x) := by linarith only [ht₁]
  have ht₂' : -4 * (birth / 4) * t = -x := by linarith only [ht₂]
  rw [ht₁', ht₂']
  exact hn γ hγ.le

private theorem cube_eq_pi (d : ℕ) :
    cube d = Set.univ.pi (fun _ : Fin d => Set.Ioo (0 : ℝ) 1) := by
  ext v
  simp [cube]

private theorem measurable_cube (d : ℕ) : MeasurableSet (cube d) := by
  rw [cube_eq_pi]
  exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)

private theorem cubeVolume_eq_pi (d : ℕ) :
    cubeVolume d =
      Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Ioo 0 1)) := by
  rw [cubeVolume, cube_eq_pi, volume_pi, Measure.restrict_pi_pi]

private theorem cubeVolume_one_integral (f : ℝ → ℝ) :
    (∫ v : Coordinates 1, f (v 0) ∂cubeVolume 1) = ∫ u in (0 : ℝ)..1, f u := by
  rw [cubeVolume_eq_pi, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  have h := (measurePreserving_piUnique
    (X := fun _ : Fin 1 => ℝ) (fun _ => (volume : Measure ℝ).restrict (Set.Ioo 0 1)))
  exact h.integral_comp' f

private theorem trio_opposite_site (rate age : ℝ) (a b outgroup : Bool) (h : a ≠ b) :
    trioSite rate age a b outgroup = cherryTerm rate age / 2 := by
  have he : Real.exp (-(4*rate*age)) = (Real.exp (-2*rate*age))^2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  cases a <;> cases b <;> cases outgroup <;>
    simp_all [trioSite, binaryTransition, cherryTerm] <;> ring

private theorem yule_loss (birth u : ℝ) (hBirth : 0 < birth) (hu : u ∈ Set.Ioo 0 1) :
    Real.exp (-(birth * yuleQuantile birth u)) = 1 - (1 - Real.exp (-birth)) * u := by
  have he : Real.exp (-birth) < 1 := by
    simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hBirth)
  have hp : 0 < 1 - (1 - Real.exp (-birth)) * u := by
    have hprod := mul_lt_mul_of_pos_left hu.2 (sub_pos.mpr he)
    nlinarith [Real.exp_pos (-birth)]
  unfold yuleQuantile
  rw [show -(birth * (-Real.log (1 - (1 - Real.exp (-birth)) * u) / birth)) =
    Real.log (1 - (1 - Real.exp (-birth)) * u) by field_simp, Real.exp_log hp]

theorem trio_clock_tilt {N : ℕ} (birth : ℝ) (hBirth : 0 < birth)
    (data : Fin N → Bool × Bool × Bool) (hOpp : ∀ i, (data i).1 ≠ (data i).2.1) :
    let L := fun v : Coordinates 1 => ∏ i : Fin N, trioSite (birth / 4)
      (yuleQuantile birth (v 0)) (data i).1 (data i).2.1 (data i).2.2
    let p := priorDensity (d := 1)
    (∀ v ∈ cube 1, L v = (((1 - Real.exp (-birth)) / 8) * v 0)^N) ∧
    evidence (cubeVolume 1) p L = ((1 - Real.exp (-birth)) / 8)^N / (N + 1 : ℝ) ∧
    relativeVariation (cubeVolume 1) p L p = (N : ℝ)^2 / (2 * N + 1 : ℝ) := by
  let C := (1 - Real.exp (-birth)) / 8
  intro L p
  have hpoint (v : Coordinates 1) (hv : v ∈ cube 1) : L v = (C * v 0)^N := by
    have hstep (i : Fin N) :
        trioSite (birth / 4) (yuleQuantile birth (v 0)) (data i).1 (data i).2.1 (data i).2.2 =
          C * v 0 := by
      rw [trio_opposite_site _ _ _ _ _ (hOpp i), cherryTerm,
        show -4 * (birth / 4) * yuleQuantile birth (v 0) =
          -(birth * yuleQuantile birth (v 0)) by ring, yule_loss birth _ hBirth (hv 0)]
      dsimp only [C]
      ring
    simp [L, hstep]
  have hp (v : Coordinates 1) : p v = 1 := by
    simp [p, priorDensity]
  have hevid : evidence (cubeVolume 1) p L = C^N / (N + 1 : ℝ) := by
    unfold evidence
    calc
      _ = ∫ v : Coordinates 1, (C * v 0)^N ∂cubeVolume 1 := integral_congr_ae <|
        (ae_restrict_mem (μ := volume) (measurable_cube 1)).mono
          fun v hv => by rw [hp, mul_one, hpoint v hv]
      _ = _ := by
        rw [cubeVolume_one_integral (fun x => (C*x)^N)]
        simp [mul_pow, intervalIntegral.integral_const_mul, integral_pow, div_eq_mul_inv]
  refine ⟨hpoint, hevid, ?_⟩
  have hmom : (∫ v : Coordinates 1, (L v * p v)^2 / p v ∂cubeVolume 1) =
      C^(2*N) / (2*N + 1 : ℝ) := by
    calc
      _ = ∫ v : Coordinates 1, (C * v 0)^(2*N) ∂cubeVolume 1 := integral_congr_ae <|
        (ae_restrict_mem (μ := volume) (measurable_cube 1)).mono
          fun v hv => by rw [hp, mul_one, div_one, hpoint v hv, ← pow_mul, Nat.mul_comm]
      _ = _ := by
        rw [cubeVolume_one_integral (fun x => (C*x)^(2*N))]
        simp [mul_pow, intervalIntegral.integral_const_mul, integral_pow, div_eq_mul_inv]
  have hC : 0 < C := by
    have h : Real.exp (-birth) < 1 := by
      simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hBirth)
    dsimp [C]
    positivity
  unfold relativeVariation
  rw [hevid, hmom, Nat.mul_comm 2 N, pow_mul]
  field_simp [ne_of_gt (pow_pos hC N)]
  ring

private theorem powers_prod {I : Type*} (s : Finset I) (f : I → ℝ) (a : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.rpow (∏ i ∈ s, f i) a = ∏ i ∈ s, Real.rpow (f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    change (∏ j ∈ insert i s, f j) ^ a = ∏ j ∈ insert i s, (f j) ^ a
    have ih' : (∏ j ∈ s, f j) ^ a = ∏ j ∈ s, (f j) ^ a :=
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hf i (Finset.mem_insert_self _ _))
        (Finset.prod_nonneg (fun j hj => hf j (Finset.mem_insert_of_mem hj))),
      ih']

private theorem monomial_factor {d : ℕ} (C : ℝ) (a v : Coordinates d) (hv : v ∈ cube d) :
    monomial C a v = C * ∏ j, Real.rpow (v j) (cumulative a j) := by
  unfold monomial ordered cumulative
  simp_rw [powers_prod _ v _ (fun k _ => (hv k).1.le)]
  congr 1
  rw [Finset.prod_comm' (s' := fun j : Fin d => Finset.univ.filter (fun i : Fin d => i ≤ j))
    (t' := Finset.univ) (fun _ _ => by simp)]
  exact Finset.prod_congr rfl (fun j _ => (Real.rpow_sum_of_pos (hv j).1 a _).symm)

private theorem power_integral (e : ℝ) (he : 0 ≤ e) :
    (∫ x : ℝ in Set.Ioo 0 1, Real.rpow x e) = 1 / (e + 1) := by
  change (∫ x : ℝ in Set.Ioo 0 1, x ^ e) = _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith)), Real.one_rpow,
    Real.zero_rpow (by linarith : e + 1 ≠ 0), sub_zero]

private theorem product_power_integral {d : ℕ} (c e : Coordinates d) (he : ∀ j, 0 ≤ e j) :
    (∫ v : Coordinates d, ∏ j : Fin d, c j * Real.rpow (v j) (e j) ∂cubeVolume d) =
      ∏ j : Fin d, c j / (e j + 1) := by
  rw [cubeVolume_eq_pi, integral_fintype_prod_eq_prod (fun j x => c j * Real.rpow x (e j))]
  exact Finset.prod_congr rfl fun j _ => by
    rw [integral_const_mul, power_integral _ (he j)]
    ring

private theorem monomial_power_ae {d : ℕ} (C : ℝ) (a : Coordinates d) (n : ℕ) :
    (fun v : Coordinates d => (monomial C a v)^n * priorDensity v) =ᵐ[cubeVolume d]
      (fun v => C^n * ∏ j : Fin d,
        (j.val + 1 : ℝ) * Real.rpow (v j) ((j.val : ℝ) + (n:ℝ) * cumulative a j)) := by
  filter_upwards [ae_restrict_mem (μ := volume) (measurable_cube d)] with v hv
  dsimp
  rw [monomial_factor C a v hv, mul_pow, ← Finset.prod_pow, priorDensity, mul_assoc,
    ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by
    change ((v j) ^ cumulative a j)^n * ((j.val + 1 : ℝ) * (v j)^j.val) =
      (j.val + 1 : ℝ) * (v j) ^ ((j.val : ℝ) + (n:ℝ) * cumulative a j)
    rw [← Real.rpow_natCast ((v j) ^ cumulative a j) n,
      ← Real.rpow_mul (hv j).1.le, mul_left_comm,
      ← Real.rpow_natCast (v j) j.val, ← Real.rpow_add (hv j).1]
    congr 2
    ring

private theorem monomial_power_integral {d : ℕ} (C : ℝ) (a : Coordinates d) (n : ℕ)
    (ha : ∀ j, 0 ≤ a j) :
    (∫ v : Coordinates d, (monomial C a v)^n * priorDensity v ∂cubeVolume d) =
      C^n * ∏ j : Fin d, (j.val + 1 : ℝ) / ((j.val + 1 : ℝ) + (n:ℝ) * cumulative a j) := by
  rw [integral_congr_ae (monomial_power_ae C a n), integral_const_mul,
    product_power_integral (fun j => (j.val+1:ℝ)) _ (fun j => by
      exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => ha i)))]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by
    congr 1
    ring

theorem monomial_moments {d : ℕ} (C : ℝ) (a : Coordinates d)
    (hC : 0 < C) (ha : ∀ j, 0 ≤ a j) :
    let p := priorDensity (d := d)
    let L := monomial C a
    let g := tiltedDensity a
    let V := relativeVariation (cubeVolume d) p L p
    evidence (cubeVolume d) p L =
      C * ∏ j : Fin d, (j.val + 1 : ℝ) / ((j.val + 1 : ℝ) + cumulative a j) ∧
    1 + V = ∏ j : Fin d,
      ((j.val + 1 : ℝ) + cumulative a j)^2 /
        ((j.val + 1 : ℝ) * ((j.val + 1 : ℝ) + 2 * cumulative a j)) ∧
    (∀ v ∈ cube d, L v * p v / evidence (cubeVolume d) p L = g v) := by
  intro p L g V
  have hcum (j : Fin d) : 0 ≤ cumulative a j := Finset.sum_nonneg fun i _ => ha i
  let S (j : Fin d) := ((j.val + 1 : ℝ) + cumulative a j)
  have hS (j : Fin d) : 0 < S j := by have hh := hcum j; dsimp [S]; positivity
  have hZ : evidence (cubeVolume d) p L = C * ∏ j, (j.val + 1 : ℝ) / S j := by
    simpa [p,L,S,evidence] using monomial_power_integral C a 1 ha
  refine ⟨hZ, ?_, ?_⟩
  · change 1 + ((∫ v, (L v * p v)^2 / p v ∂cubeVolume d) /
      (evidence (cubeVolume d) p L)^2 - 1) = _
    simp_rw [density_second_at_prior]
    rw [hZ]
    have hm : (∫ v : Coordinates d, L v ^ 2 * p v ∂cubeVolume d) =
        C^2 * ∏ j : Fin d, (j.val + 1 : ℝ) / ((j.val + 1 : ℝ) + 2 * cumulative a j) := by
      simpa [L,p] using monomial_power_integral C a 2 ha
    rw [hm, mul_pow]
    have hc2 : C^2 ≠ 0 := (pow_ne_zero _ hC.ne')
    rw [mul_div_mul_left _ _ hc2, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    rw [show ∀ x : ℝ, 1 + (x - 1) = x from fun x => by ring]
    apply Finset.prod_congr rfl
    intro j _
    have hden : 0 < (j.val + 1 : ℝ) + 2 * cumulative a j := by
      have hh := hcum j
      positivity
    dsimp [S]
    field_simp [ne_of_gt (hS j), hden.ne']
  · intro v hv
    have hfirst : L v * p v =
        C * ∏ j : Fin d, (j.val + 1 : ℝ) * Real.rpow (v j) ((j.val : ℝ) + cumulative a j) := by
      change monomial C a v * priorDensity v = _
      rw [monomial_factor C a v hv, priorDensity, mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      exact Finset.prod_congr rfl fun j _ => by
        change (v j) ^ cumulative a j * ((j.val + 1 : ℝ) * (v j)^j.val) =
          (j.val + 1 : ℝ) * (v j) ^ ((j.val : ℝ) + cumulative a j)
        rw [mul_left_comm, ← Real.rpow_natCast (v j) j.val, ← Real.rpow_add (hv j).1,
          add_comm (cumulative a j)]
    rw [hfirst, hZ, mul_div_mul_left _ _ hC.ne', ← Finset.prod_div_distrib]
    unfold g tiltedDensity
    apply Finset.prod_congr rfl
    intro j _
    dsimp [S]
    field_simp [ne_of_gt (hS j)]

private theorem product_power_integrable {d : ℕ} (c e : Coordinates d) (he : ∀ j, 0 ≤ e j) :
    Integrable (fun v : Coordinates d => ∏ j : Fin d, c j * Real.rpow (v j) (e j))
      (cubeVolume d) := by
  rw [cubeVolume_eq_pi]
  have hf (j : Fin d) : Integrable (fun x : ℝ => c j * Real.rpow x (e j))
      ((volume : Measure ℝ).restrict (Set.Ioo 0 1)) := by
    have hc : Continuous (fun x : ℝ => c j * Real.rpow x (e j)) :=
      continuous_const.mul (Real.continuous_rpow_const (he j))
    exact (hc.integrableOn_Icc (μ := volume) (a := 0) (b := 1)).mono_set Set.Ioo_subset_Icc_self
  exact Integrable.fintype_prod (f := fun j x => c j * Real.rpow x (e j)) hf

private theorem cube_product_density {d : ℕ} (e : Coordinates d) (he : ∀ j, 0 ≤ e j) :
    Density (cubeVolume d) (fun v : Coordinates d =>
      ∏ j : Fin d, (e j + 1) * Real.rpow (v j) (e j)) := by
  refine ⟨?_, ?_, product_power_integrable _ _ he, ?_⟩
  · exact (continuous_finsetProd _ (fun j _ =>
      continuous_const.mul ((Real.continuous_rpow_const (he j)).comp (continuous_apply j)))).measurable
  · filter_upwards [ae_restrict_mem (μ := volume) (measurable_cube d)] with v hv
    exact Finset.prod_nonneg (fun j _ =>
      mul_nonneg (by linarith [he j]) (Real.rpow_nonneg (hv j).1.le _))
  · rw [product_power_integral _ _ he]
    exact Finset.prod_eq_one (fun j _ => div_self (by linarith [he j]))

theorem monomial_guide {d : ℕ} (C δ : ℝ) (a : Coordinates d)
    (hC : 0 < C) (hδ : δ ∈ Set.Ioo 0 1) (ha : ∀ j, 0 ≤ a j) :
    let p := priorDensity (d := d)
    let L := monomial C a
    let g := tiltedDensity a
    let V := relativeVariation (cubeVolume d) p L p
    evidence (cubeVolume d) p L =
      C * ∏ j : Fin d, (j.val + 1 : ℝ) / ((j.val + 1 : ℝ) + cumulative a j) ∧
    1 + V = ∏ j : Fin d,
      ((j.val + 1 : ℝ) + cumulative a j)^2 /
        ((j.val + 1 : ℝ) * ((j.val + 1 : ℝ) + 2 * cumulative a j)) ∧
    (∀ v ∈ cube d, L v * p v / evidence (cubeVolume d) p L = g v) ∧
    relativeVariation (cubeVolume d) p L (mix δ p g) ≤ δ * V ∧
    ((∃ j, 0 < a j) → relativeVariation (cubeVolume d) p L (mix δ p g) < V) := by
  intro p L g V
  let μ := cubeVolume d
  let Z := evidence μ p L
  obtain ⟨hZ, hV, htilt⟩ := monomial_moments C a hC ha
  have hcum (j : Fin d) : 0 ≤ cumulative a j := Finset.sum_nonneg fun i _ => ha i
  have hZpos : 0 < Z := by
    dsimp only [Z, μ, p, L]
    rw [hZ]
    apply mul_pos hC (Finset.prod_pos (fun j _ => div_pos (by positivity) ?_))
    have h := hcum j
    positivity
  have hp : Density μ p := by
    have he : p = fun v : Coordinates d =>
        ∏ j : Fin d, ((j.val : ℝ) + 1) * Real.rpow (v j) (j.val : ℝ) := by
      funext v
      exact Finset.prod_congr rfl fun j _ =>
        congrArg (((j.val : ℝ) + 1) * ·) (Real.rpow_natCast (v j) j.val).symm
    rw [he]
    exact cube_product_density (fun j : Fin d => (j.val : ℝ)) (fun _ => Nat.cast_nonneg _)
  have hg : Density μ g := by
    have he (j : Fin d) : 0 ≤ (j.val:ℝ) + cumulative a j :=
      add_nonneg (Nat.cast_nonneg _) (hcum j)
    have hf : g = fun v : Coordinates d =>
        ∏ j : Fin d, ((j.val : ℝ) + cumulative a j + 1) *
          Real.rpow (v j) ((j.val : ℝ) + cumulative a j) := by
      funext v
      unfold g tiltedDensity
      apply Finset.prod_congr rfl
      intro j _
      ring
    rw [hf]
    exact cube_product_density (fun j : Fin d => (j.val:ℝ) + cumulative a j) he
  have hLm : Measurable L := by
    have ho (j : Fin d) : Continuous (fun v : Coordinates d => ordered v j) :=
      continuous_finsetProd _ (fun i _ => continuous_apply i)
    exact (continuous_const.mul (continuous_finsetProd _ (fun j _ =>
      (Real.continuous_rpow_const (ha j)).comp (ho j)))).measurable
  have haec : ∀ᵐ v ∂μ, v ∈ cube d := ae_restrict_mem (measurable_cube d)
  have hLn : ∀ᵐ v ∂μ, 0 ≤ L v := haec.mono fun v hv => by
    change 0 ≤ monomial C a v
    rw [monomial_factor C a v hv]
    exact mul_nonneg hC.le (Finset.prod_nonneg (fun j _ => Real.rpow_nonneg (hv j).1.le _))
  have hgp (v : Coordinates d) (hv : v ∈ cube d) : 0 < g v := by
    apply Finset.prod_pos
    intro j _
    have h := hcum j
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (hv j).1 _)
  have hcover : ∀ᵐ v ∂μ, 0 < L v * p v → 0 < g v := haec.mono fun v hv _ => hgp v hv
  have hp2 : Integrable (fun v => (L v)^2 * p v) μ := by
    apply Integrable.congr _ (monomial_power_ae C a 2).symm
    exact (product_power_integrable _ _ (fun j =>
      add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (hcum j)))).const_mul _
  have hratio : (fun v => (L v * p v)^2 / g v) =ᵐ[μ] (fun v => Z^2 * g v) := by
    filter_upwards [haec] with v hv
    have h := (div_eq_iff hZpos.ne').mp (htilt v hv)
    rw [show L v * p v = Z * g v by simpa only [mul_comm] using h]
    exact density_second_at_prior Z (g v)
  have hg2 := (hg.2.2.1.const_mul (Z^2)).congr hratio.symm
  have hzero : relativeVariation μ p L g = 0 := by
    unfold relativeVariation
    rw [integral_congr_ae hratio, integral_const_mul, hg.2.2.2, mul_one]
    change Z^2 / Z^2 - 1 = 0
    rw [div_self (pow_ne_zero _ hZpos.ne'), sub_self]
  have hmix : relativeVariation μ p L (mix δ p g) ≤ δ * V := by
    simpa only [hzero, mul_zero, add_zero] using
      defensive_relative_variance μ p g L δ hp hg hδ hLm hLn hZpos hcover hp2 hg2
  refine ⟨hZ, hV, htilt, hmix, ?_⟩
  rintro ⟨j,hj⟩
  let f (i : Fin d) := ((i.val + 1 : ℝ) + cumulative a i)^2 /
    ((i.val + 1 : ℝ) * ((i.val + 1 : ℝ) + 2 * cumulative a i))
  have hpos : 0 < cumulative a j := by
    have he : j ∈ Finset.univ.filter (fun k : Fin d => k ≤ j) := by simp
    exact hj.trans_le (Finset.single_le_sum (fun i _ => ha i) he)
  have hbase (i : Fin d) : 0 < (i.val + 1 : ℝ) * ((i.val + 1 : ℝ) + 2 * cumulative a i) := by
    have hh := hcum i
    positivity
  have hge (i : Fin d) : 1 ≤ f i := by
    apply (le_div_iff₀ (hbase i)).mpr
    nlinarith only [sq_nonneg (cumulative a i)]
  have hgt : 1 < f j := by
    apply (lt_div_iff₀ (hbase j)).mpr
    nlinarith only [sq_pos_of_pos hpos]
  have hprod : (∏ _i : Fin d, (1:ℝ)) < ∏ i, f i :=
    Finset.prod_lt_prod₀ (fun _ _ => zero_lt_one) (fun i _ => hge i) ⟨j, Finset.mem_univ j, hgt⟩
  have hVpos : 0 < V := by
    have hh : 1 < ∏ i, f i := by simpa using hprod
    change 1 + V = ∏ i, f i at hV
    rw [← hV] at hh
    linarith
  exact hmix.trans_lt (by nlinarith [mul_pos (sub_pos.mpr hδ.2) hVpos])

end NodeTimeImportanceChallenge
