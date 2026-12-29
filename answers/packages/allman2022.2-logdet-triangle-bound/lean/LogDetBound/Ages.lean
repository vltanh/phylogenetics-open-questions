module

public import LogDetBound.ModeDefs

@[expose] public section
namespace LogDetBound

noncomputable section

open Real

theorem mode_inverse {N x : ℝ} (hn : 0 < N) (hx : 0 < x) :
    mode N (age N x) 1 = x := by
  simp only [mode, age, one_mul, neg_mul, neg_neg]
  rw [Real.exp_log (by positivity)]
  field_simp

theorem age_order {N x y : ℝ} (hn : 0 < N) (hx : 0 < x) (h : x < y) :
    age N y < age N x := by
  apply neg_lt_neg
  exact Real.log_lt_log (by positivity) (mul_lt_mul_of_pos_left h (by positivity))

theorem age_positive {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    ∃ N, 0 < N ∧ 0 < age N x := by
  let N := (1 - x) / (2*x)
  have hn : 0 < N := div_pos (sub_pos.mpr hx') (by positivity)
  refine ⟨N,hn,neg_pos.mpr (Real.log_neg (by positivity) ?_)⟩
  unfold N
  field_simp
  linarith

theorem mode_root (m : ℕ) {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ x = a ^ (m+1) := by
  exact ⟨x ^ (((m+1 : ℕ) : ℝ)⁻¹),Real.rpow_pos_of_pos hx _,
    Real.rpow_lt_one hx.le hx' (by positivity),
    (Real.rpow_inv_natCast_pow hx.le (Nat.succ_ne_zero m)).symm⟩

theorem age_average (f : ℝ → ℝ) {a b : ℝ} (h : a ≤ b) (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ c ∈ Set.Icc a b, f c = (f a + f b)/2 := by
  rcases le_total (f a) (f b) with hh|hh
  · exact intermediate_value_Icc h hf ⟨by linarith,by linarith⟩
  · exact intermediate_value_Icc' h hf ⟨by linarith,by linarith⟩

theorem tree_markers {x y : ℝ} (hy : 0 < y) (hyx : y < x) (hx : x < 1) :
    ∃ N a b c d : ℝ, 0 < N ∧ 0 < a ∧ a < b ∧ b < c ∧ c < d ∧
      x = (mode N a 1 + mode N b 1) / 2 ∧ y = (mode N c 1 + mode N d 1) / 2 := by
  obtain ⟨r,hr,hu⟩ := exists_between (show 0 < min (1-x) (min ((x-y)/2) y)
    from lt_min (sub_pos.mpr hx) (lt_min (by linarith) hy))
  simp only [lt_min_iff] at hu
  have hd : 0 < y-r := by linarith
  have hc : 0 < y+r := by linarith
  have hb : 0 < x-r := by linarith
  have ha : 0 < x+r := by linarith
  obtain ⟨N,hn,hp⟩ := age_positive ha (by linarith)
  refine ⟨N,age N (x+r),age N (x-r),age N (y+r),age N (y-r),hn,hp,
    age_order hn hb (by linarith),age_order hn hc (by linarith),
    age_order hn hd (by linarith),?_⟩
  rw [mode_inverse hn ha,mode_inverse hn hb,mode_inverse hn hc,mode_inverse hn hd]
  constructor <;> ring

theorem tree_witness (m : ℕ) {x y z : ℝ} (h : region .tree x y z) :
    witness .tree m x y z := by
  obtain ⟨hx,hx',hy,hy',_,_,hz,hl⟩ := h
  obtain ⟨X,hX,hX',eX⟩ := mode_root m hx hx'
  obtain ⟨Y,hY,hY',eY⟩ := mode_root m hy hy'
  have hlt : Y < X := by
    by_contra! hn
    rw [eX,eY] at hl
    exact hl.not_ge (pow_le_pow_left₀ hX.le hn _)
  obtain ⟨N,a,b,c,d,hn,ha,hb,hc,hd,he,hf⟩ := tree_markers hY hlt hX'
  exact ⟨N,a,b,c,d,hn,ha,hb,hc,hd,by rw [eX,he],by rw [eY,hf],hz⟩

theorem skew_markers {x y z : ℝ} (hx : 0 < x) (hz' : z < 1)
    (hxy : x < y) (hxz : x < z) (h : z*y < x) :
    ∃ N a b T q : ℝ, 0 < N ∧ 0 < a ∧ a < b ∧ b < T ∧ 0 < q ∧ q < 1 ∧
      x = betweenModes N b T q 1 ∧ y = betweenModes N a T q 1 ∧ z = mode N b 1 := by
  have hz := hx.trans hxz
  have hs := sub_pos.mpr hz'
  obtain ⟨q,hq,hq'⟩ := exists_between (show (y-x)/(1-z) < x/z from
    (div_lt_div_iff₀ hs hz).mpr (by linarith))
  have h₁ := (div_lt_iff₀ hs).mp hq
  have h₂ := (lt_div_iff₀ hz).mp hq'
  have hp : 0 < q := lt_trans (div_pos (sub_pos.mpr hxy) hs) hq
  have hp' : q < 1 := hq'.trans ((div_lt_one hz).mpr hxz)
  let g := (x - q*z) / (1-q)
  let j := z + (y-x)/q
  have hg : 0 < g := div_pos (sub_pos.mpr h₂) (sub_pos.mpr hp')
  have hg' : g < z := (div_lt_iff₀ (sub_pos.mpr hp')).mpr (by linarith)
  have hj : z < j := lt_add_of_pos_right _ (div_pos (sub_pos.mpr hxy) hp)
  have hj' : j < 1 := by
    unfold j
    have hh := (div_lt_iff₀ hp).mpr (show y-x < (1-z)*q by linarith)
    linarith
  obtain ⟨N,hn,ha⟩ := age_positive (hz.trans hj) hj'
  refine ⟨N,age N j,age N z,age N g,q,hn,ha,age_order hn hz hj,age_order hn hg hg',
    hp,hp',?_,?_,(mode_inverse hn hz).symm⟩
  · rw [betweenModes,mode_inverse hn hz,mode_inverse hn hg]
    unfold g
    have := sub_pos.mpr hp'
    field_simp
    ring
  · rw [betweenModes,mode_inverse hn (hz.trans hj),mode_inverse hn hg]
    unfold g j
    have := sub_pos.mpr hp'
    field_simp
    ring

theorem skew_witness (m : ℕ) {x y z : ℝ} (h : region .skew x y z) :
    witness .skew m x y z := by
  obtain ⟨hx,hx',hy,hy',hz,hz',hxy,hxz,hm⟩ := h
  obtain ⟨X,hX,_,eX⟩ := mode_root m hx hx'
  obtain ⟨Y,hY,_,eY⟩ := mode_root m hy hy'
  obtain ⟨Z,hZ,hZ',eZ⟩ := mode_root m hz hz'
  have h₁ : X < Y := by
    by_contra! hn
    exact hxy.not_ge (by rw [eX,eY]; exact pow_le_pow_left₀ hY.le hn _)
  have h₂ : X < Z := by
    by_contra! hn
    exact hxz.not_ge (by rw [eX,eZ]; exact pow_le_pow_left₀ hZ.le hn _)
  have h₃ : Z*Y < X := by
    by_contra! hn
    apply hm.not_ge
    rw [eZ,eY,eX,← mul_pow]
    exact pow_le_pow_left₀ hX.le hn _
  obtain ⟨N,a,b,T,q,hn,ha,hb,ht,hq,hq',he,hf,hg⟩ := skew_markers hX hZ' h₁ h₂ h₃
  exact ⟨N,a,b,T,q,hn,ha,hb,ht,hq,hq',by rw [eX,he],by rw [eY,hf],by rw [eZ,hg]⟩

end

end LogDetBound
