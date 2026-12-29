module

public import LogDetBound.Ages

@[expose] public section
namespace LogDetBound

noncomputable section

open Real Filter Topology

theorem stretch_limit {a b : ℝ} (hab : a < b) {w : ℝ → ℝ} {u : ℝ}
    (hw : Tendsto w atTop (𝓝 u)) :
    Tendsto (fun r => stretch r a b (w r)) atTop (𝓝 (exp (-a))) := by
  have hid : Tendsto (fun x : ℝ => x) atTop atTop := tendsto_id
  have ht : Tendsto (fun x : ℝ => 1+x) atTop atTop :=
    tendsto_atTop_mono (fun x => le_add_of_nonneg_left zero_le_one) hid
  have hp : Tendsto (fun x : ℝ => x/(1+x)) atTop (𝓝 1) := by
    have h := ht.inv_tendsto_atTop.const_sub 1
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Pi.inv_apply]
    field_simp
    ring
  have h₁ : Tendsto (fun r => exp (-(1+r)*(b-a))) atTop (𝓝 0) := by
    simp only [neg_mul]
    exact tendsto_exp_neg_atTop_nhds_zero.comp (ht.atTop_mul_const (sub_pos.mpr hab))
  have h₂ : Tendsto (fun r => exp (-r*(b-a))) atTop (𝓝 0) := by
    simp only [neg_mul]
    exact tendsto_exp_neg_atTop_nhds_zero.comp (hid.atTop_mul_const (sub_pos.mpr hab))
  have he := ((hp.const_mul (exp (-a))).mul (h₁.const_sub 1)).add (h₂.mul hw)
  simpa only [stretch,mul_one,sub_zero,zero_mul,add_zero] using he

theorem early_limit (N q : ℝ) {a b s T : ℝ} (hab : a < b) (hb : b < s) (ht : s < T) :
    Tendsto (fun r => earlyMean N r a b s T q) atTop (𝓝 ((exp (-a)+exp (-b))/2)) := by
  have hu := stretch_limit ht (tendsto_const_nhds (x := mode N T 1))
  have he : Tendsto (fun r => atHybrid N r s T q) atTop
      (𝓝 (q^2 * mode N s 1 + (1-q)^2 * exp (-s) + 2*q*(1-q)*mode N T 1)) :=
    ((hu.const_mul _).const_add _).add_const _
  exact ((stretch_limit (hab.trans hb) he).add (stretch_limit hb he)).div_const 2

theorem early_rate (N q : ℝ) {a b s T x : ℝ} (hab : a < b) (hb : b < s) (ht : s < T)
    (hx : x < exp (-s)) (hl : q^2 * mode N s 1 + (1-q^2) * mode N T 1 < x) :
    ∃ r : ℝ, 0 < r ∧ earlyMean N r a b s T q = x := by
  have h₁ : x < (exp (-a) + exp (-b))/2 := by
    linarith only [hx,Real.exp_lt_exp.mpr (neg_lt_neg hb),
      Real.exp_lt_exp.mpr (neg_lt_neg hab)]
  have h₂ : earlyMean N 0 a b s T q < x := by
    simp only [earlyMean,stretch,atHybrid,neg_zero,zero_mul,add_zero,
      div_one,mul_zero,Real.exp_zero,zero_add,one_mul]
    linarith only [hl]
  obtain ⟨R,hr,hu⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((early_limit N q hab hb ht).eventually_const_lt h₁)).exists
  have hc : ContinuousOn (fun r => earlyMean N r a b s T q) (Set.Icc 0 R) := by
    intro r h
    have h' : 0 < 1+r := by linarith [h.1]
    apply ContinuousAt.continuousWithinAt
    unfold earlyMean atHybrid stretch
    fun_prop (disch := exact h'.ne')
  obtain ⟨r,⟨hp,_⟩,he⟩ := intermediate_value_Ioo hr.le hc (show x ∈ _ from ⟨h₂,hu⟩)
  exact ⟨r,hp,he⟩

theorem triangle_markers {x y : ℝ} (hx : 0 < x) (hx' : x < 1) (hy : 0 < y)
    (hy' : y < 1) (h : y^2 < x) :
    ∃ N s T q : ℝ, 0 < N ∧ 0 < s ∧ s < T ∧ 0 < q ∧ q < 1 ∧
      y = betweenModes N s T q 1 ∧ x < exp (-s) ∧
      q^2 * mode N s 1 + (1-q^2) * mode N T 1 < x := by
  obtain ⟨m,hm,hm'⟩ := exists_between (show max x (max y (y^2/x)) < 1
    from max_lt hx' (max_lt hy' ((div_lt_one hx).mpr h)))
  simp only [max_lt_iff] at hm
  have hp := hx.trans hm.1
  have hf : y^2/m < x := (div_lt_iff₀ hp).mpr
    (by linarith only [(div_lt_iff₀ hx).mp hm.2.2])
  obtain ⟨z,hz,hz'⟩ := exists_between (lt_min hy (sub_pos.mpr hf))
  rw [lt_min_iff] at hz'
  let q := (y-z)/(m-z)
  have hzm := hz'.1.trans hm.2.1
  have hq : 0 < q := div_pos (sub_pos.mpr hz'.1) (sub_pos.mpr hzm)
  have hq' : q < 1 := (div_lt_one (sub_pos.mpr hzm)).mpr (by linarith)
  have he : q*(m-z) = y-z := div_mul_cancel₀ _ (sub_pos.mpr hzm).ne'
  have hk : q*m < y := by nlinarith only [he,hq',hz]
  have hn : q^2 * m < y^2/m := by
    apply (lt_div_iff₀ hp).mpr
    nlinarith only [pow_lt_pow_left₀ hk (mul_pos hq hp).le (by decide : 2 ≠ 0)]
  obtain ⟨N,hN,ha⟩ := age_positive hp hm'
  refine ⟨N,age N m,age N z,q,hN,ha,age_order hN hz hzm,hq,hq',?_,?_,?_⟩
  · rw [betweenModes,mode_inverse hN hp,mode_inverse hN hz]
    linarith only [he]
  · rw [age,neg_neg,Real.exp_log (by positivity)]
    nlinarith only [hm.1,hN,hp]
  · rw [mode_inverse hN hp,mode_inverse hN hz]
    nlinarith only [hz'.2,hn,mul_nonneg (sq_nonneg q) hz.le]

theorem triangle_witness (m : ℕ) {x y z : ℝ} (h : region .triangle x y z) :
    witness .triangle m x y z := by
  obtain ⟨hx,hx',hy,hy',_,_,hz,hl⟩ := h
  obtain ⟨X,hX,hX',eX⟩ := mode_root m hx hx'
  obtain ⟨Y,hY,hY',eY⟩ := mode_root m hy hy'
  have hlt : Y^2 < X := by
    by_contra! hn
    apply hl.not_ge
    rw [eX,eY,← pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ hX.le hn _
  obtain ⟨N,s,T,q,hN,hs,hT,hq,hq',he,hu,hf⟩ := triangle_markers hX hX' hY hY' hlt
  obtain ⟨b,hb,hb'⟩ := exists_between hs
  obtain ⟨a,ha,ha'⟩ := exists_between hb
  obtain ⟨r,hr,hr'⟩ := early_rate N q ha' hb' hT hu hf
  exact ⟨N,r,a,b,s,T,q,hN,hr,ha,ha',hb',hT,hq,hq',by rw [hr',eX],by rw [← he,eY],hz⟩

end

end LogDetBound
