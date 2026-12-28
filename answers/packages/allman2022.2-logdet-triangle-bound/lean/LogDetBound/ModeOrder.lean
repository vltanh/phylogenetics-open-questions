module

public import LogDetBound.ModeDefs

@[expose] public section
namespace LogDetBound

noncomputable section

open Real

theorem mode_bounds {N a s : ℝ} (hn : 0 < N) (ha : 0 < a) (hs : 0 < s) :
    0 < mode N a s ∧ mode N a s < exp (-s*a) ∧ exp (-s*a) < 1 := by
  unfold mode
  have h : 1 < 1 + s*N := lt_add_of_pos_right _ (mul_pos hs hn)
  exact ⟨by positivity,div_lt_self (exp_pos _) h,Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hs) ha)⟩

theorem mode_order {N a b s : ℝ} (hn : 0 < N) (hab : a < b) (hs : 0 < s) :
    mode N b s < mode N a s :=
  (div_lt_div_iff_of_pos_right (by positivity : 0 < 1 + s*N)).mpr
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hab (neg_lt_zero.mpr hs)))

theorem between_bounds {N a b q s : ℝ} (hn : 0 < N) (ha : 0 < a) (hab : a < b)
    (hq : 0 < q) (hq' : q < 1) (hs : 0 < s) :
    0 < mode N b s ∧ mode N b s < betweenModes N a b q s ∧
      betweenModes N a b q s < q + (1-q) * mode N b s ∧
      q + (1-q) * mode N b s < 1 := by
  have hb := mode_bounds hn (ha.trans hab) hs
  have hh := mode_bounds hn ha hs
  have hh' := mode_order hn hab hs
  unfold betweenModes
  exact ⟨hb.1,by linarith only [mul_lt_mul_of_pos_left hh' hq],
    by linarith only [mul_lt_mul_of_pos_left (hh.2.1.trans hh.2.2) hq],
    by linarith only [mul_lt_mul_of_pos_left (hb.2.1.trans hb.2.2) (sub_pos.mpr hq')]⟩

theorem stretch_bounds {r a b w : ℝ} (hr : 0 < r) (hab : a < b) (hw : w ≤ exp (-b)) :
    w < stretch r a b w ∧ stretch r a b w < exp (-a) := by
  let p := exp (-r*(b-a))
  have hp : 0 < p := exp_pos _
  have hp' : p < 1 := exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr) (sub_pos.mpr hab))
  have he : exp (-a) * exp (-(1+r)*(b-a)) = p * exp (-b) := by
    unfold p
    rw [← exp_add,← exp_add]
    congr 1
    ring
  have hst : stretch r a b w =
      (r*(exp (-a) - p*exp (-b)) + (1+r)*p*w)/(1+r) := by
    unfold stretch p
    unfold p at he
    field_simp
    simp only [neg_mul] at he
    linear_combination -r * he
  have h₁ : p * exp (-b) < exp (-a) := by
    apply lt_trans (mul_lt_of_lt_one_left (exp_pos _) hp')
    exact exp_lt_exp.mpr (neg_lt_neg hab)
  have h₂ : 1-p ≤ r*(b-a) := by
    unfold p
    linarith only [Real.add_one_le_exp (-r*(b-a))]
  have h₃ : (b-a)*exp (-b) < exp (-a) - exp (-b) := by
    have h := mul_lt_mul_of_pos_right (Real.add_one_lt_exp (sub_pos.mpr hab).ne')
      (exp_pos (-b))
    rw [← Real.exp_add,show b-a + -b = -a by ring] at h
    linarith
  rw [hst]
  constructor
  · apply (lt_div_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right h₂ (exp_pos (-b)).le,
      mul_lt_mul_of_pos_left h₃ hr,
      mul_le_mul_of_nonneg_left hw (mul_pos (add_pos one_pos hr) (sub_pos.mpr hp')).le]
  · apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [h₁,mul_le_mul_of_nonneg_left hw (mul_pos (add_pos one_pos hr) hp).le]

theorem hybrid_bounds {N r s T q : ℝ} (hN : 0 < N) (hr : 0 < r)
    (hs : 0 < s) (ht : s < T) (hq : 0 < q) (hq' : q < 1) :
    betweenModes N s T q 1 ^ 2 < atHybrid N r s T q ∧ atHybrid N r s T q < exp (-s) := by
  let g := mode N T 1
  let h := mode N s 1
  let c := betweenModes N s T q 1
  have hh := mode_bounds hN hs one_pos
  have hg := mode_bounds hN (hs.trans ht) one_pos
  simp only [neg_mul,one_mul] at hh hg
  have hgh : g < h := mode_order hN ht one_pos
  have hu := stretch_bounds hr ht hg.2.1.le
  have hc : 0 < c := by
    unfold c betweenModes
    exact add_pos (mul_pos hq hh.1) (mul_pos (sub_pos.mpr hq') hg.1)
  have he : q^2 * h + (1-q^2) * g - c^2 =
      g*(1-c)^2 + (h-g)*(q-c)^2 + (1-h)*c^2 := by
    unfold c betweenModes h g
    ring
  have hl : c^2 < q^2 * h + (1-q^2) * g := by
    rw [← sub_pos,he]
    exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hg.1.le (sq_nonneg _))
      (mul_nonneg (sub_nonneg.mpr hgh.le) (sq_nonneg _)))
      (mul_pos (sub_pos.mpr (hh.2.1.trans hh.2.2)) (sq_pos_of_pos hc))
  unfold atHybrid
  unfold c h g at hl
  constructor
  · linarith only [hl,mul_le_mul_of_nonneg_left hu.1.le (sq_nonneg (1-q))]
  · have hgg := hg.2.1.trans (Real.exp_lt_exp.mpr (neg_lt_neg ht))
    linarith only [mul_lt_mul_of_pos_left hh.2.1 (sq_pos_of_pos hq),
      mul_le_mul_of_nonneg_left hu.2.le (sq_nonneg (1-q)),
      mul_le_mul_of_nonneg_left hgg.le
        (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hq) (sub_pos.mpr hq')).le]

theorem triangle_inside (m : ℕ) {x y z : ℝ} (h : witness .triangle m x y z) :
    region .triangle x y z := by
  obtain ⟨N,r,a,b,s,T,q,hN,hr,ha,hb,hs,ht,hq,hq',hx,hy,hz⟩ := h
  have hp := (ha.trans hb).trans hs
  have hh := hybrid_bounds hN hr hp ht hq hq'
  have h₁ := stretch_bounds hr (hb.trans hs) hh.2.le
  have h₂ := stretch_bounds hr hs hh.2.le
  have hu := between_bounds hN hp ht hq hq' one_pos
  have hc := hu.1.trans hu.2.1
  have hc' := hu.2.2.1.trans hu.2.2.2
  have he : betweenModes N s T q 1 ^ 2 < earlyMean N r a b s T q := by
    unfold earlyMean
    linarith only [hh.1,h₁.1,h₂.1]
  have hw : earlyMean N r a b s T q < 1 := by
    unfold earlyMean
    linarith only [h₁.2,h₂.2,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha),
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (ha.trans hb))]
  have hx' := (sq_nonneg _).trans_lt he
  have hy' := pow_pos hc (m+1)
  have hv := pow_lt_one₀ hc.le hc' (Nat.succ_ne_zero m)
  rw [hz,hx,hy]
  refine ⟨pow_pos hx' _,pow_lt_one₀ hx'.le hw (Nat.succ_ne_zero _),hy',hv,hy',hv,rfl,?_⟩
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  exact pow_lt_pow_left₀ he (sq_nonneg _) (Nat.succ_ne_zero _)

end

end LogDetBound
