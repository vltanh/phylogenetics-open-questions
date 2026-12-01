import CyclicBlocks
import QuartetApplication

namespace QuartetSoundness.Cyclic
open Filter Topology
set_option autoImplicit false

noncomputable def sampleSize (n : ℕ) (d : ℝ) : ℕ :=
  min n (148 * ⌈Real.log 6 / d⌉₊)

theorem sampleSize_bound {n : ℕ} {d : ℝ} (hd : 0<d) (hd1 : d≤1) :
    (sampleSize n d : ℝ)*d ≤ 444 := by
  have hlog : Real.log 6 < 2 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_gt_d9,sq_nonneg (Real.exp 1-2)]
  have hm := Nat.ceil_lt_add_one (show 0 ≤ Real.log 6/d by positivity)
  have hmd := mul_lt_mul_of_pos_right hm hd
  rw [add_mul,div_mul_cancel₀ _ hd.ne',one_mul] at hmd
  have hc : (sampleSize n d : ℝ) ≤ 148*(⌈Real.log 6/d⌉₊:ℝ) := by
    exact_mod_cast (min_le_right n (148*⌈Real.log 6/d⌉₊))
  calc _ ≤ (148*(⌈Real.log 6/d⌉₊:ℝ))*d := mul_le_mul_of_nonneg_right hc hd.le
       _ ≤ 444 := by linarith

theorem quartic_soundness {n : ℕ} (Q : System n) {d : ℝ} (hn : 5≤n)
    (hd : 0<d) (hd1 : d≤1)
    (sound : 2*n.choose (sampleSize n d) ≤
      3*(badSamples Finset.univ (badSet Q) (sampleSize n d)).card) :
    80*d^4*(n.choose 5 : ℝ) ≤ (444:ℝ)^4*(badSet Q).card := by
  let k := sampleSize n d
  have hpos : 0 < ⌈Real.log 6/d⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have h5 : 5≤k := le_min hn (by omega)
  have hkn : k≤n := min_le_left _ _
  have hh : 10*(n.choose 5:ℝ) ≤ 3*(k.choose 4:ℝ)*(badSet Q).card := by
    exact_mod_cast quartet_lower Q k h5 hkn sound
  have hb := Nat.choose_le_pow_div (α := ℝ) 4 k
  norm_num [Nat.factorial] at hb
  have hh' : 80*(n.choose 5:ℝ) ≤ (k:ℝ)^4*(badSet Q).card := by
    have hp := mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ (badSet Q).card by positivity)
    linarith
  have hk := pow_le_pow_left₀ (show (0:ℝ) ≤ k*d by positivity) (sampleSize_bound (n:=n) hd hd1) 4
  calc _ = (80*(n.choose 5:ℝ))*d^4 := by ring
       _ ≤ ((k:ℝ)^4*(badSet Q).card)*d^4 := mul_le_mul_of_nonneg_right hh' (by positivity)
       _ = ((k:ℝ)*d)^4*(badSet Q).card := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right hk (by positivity)

noncomputable def familyDistance (t : ℕ) : ℝ := 9*(t.choose 3 : ℝ)/((3*t).choose 4 : ℝ)
noncomputable def familyBad (t : ℕ) : ℝ := 9*(t.choose 3 : ℝ)/((3*t).choose 5 : ℝ)

private theorem choose3 (n : ℕ) : (n.choose 3 : ℝ) = n*(n-1)*(n-2)/6 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  norm_num [descPochhammer_succ_right,descPochhammer_zero,Nat.factorial]
private theorem choose4 (n : ℕ) : (n.choose 4 : ℝ) = n*(n-1)*(n-2)*(n-3)/24 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  norm_num [descPochhammer_succ_right,descPochhammer_zero,Nat.factorial]
private theorem choose5 (n : ℕ) : (n.choose 5 : ℝ) = n*(n-1)*(n-2)*(n-3)*(n-4)/120 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  norm_num [descPochhammer_succ_right,descPochhammer_zero,Nat.factorial]

theorem family_fractions (t : ℕ) (ht : 3 ≤ t) :
    familyDistance t = 4*(t-2)/((3*t-2)*(3*t-1)) ∧
    familyBad t = 20*(t-2)/((3*t-4)*(3*t-2)*(3*t-1)) := by
  have h : 3 ≤ (t : ℝ) := by exact_mod_cast ht
  simp only [familyDistance,familyBad,choose3,choose4,choose5,Nat.cast_mul,Nat.cast_ofNat]
  have h0 : (t : ℝ) ≠ 0 := by linarith
  have h1 : 3*(t:ℝ)-1 ≠ 0 := by linarith
  have h2 : 3*(t:ℝ)-2 ≠ 0 := by linarith
  have h3 : 3*(t:ℝ)-3 ≠ 0 := by linarith
  have h4 : 3*(t:ℝ)-4 ≠ 0 := by linarith
  constructor <;> field_simp [h0,h1,h2,h3,h4] <;> ring

theorem scaled_distance_limit : Tendsto (fun t : ℕ => (t : ℝ)*familyDistance t) atTop (𝓝 (4/9)) := by
  let f := fun x : ℝ => 4*(1-2*x)/((3-2*x)*(3-x))
  have hc : ContinuousAt f 0 := by unfold f; fun_prop (disch := norm_num)
  have hh := hc.tendsto.comp tendsto_one_div_atTop_nhds_zero_nat
  have h0 : f 0 = 4/9 := by norm_num [f]
  rw [h0] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 3] with t ht
  have h : 3 ≤ (t : ℝ) := by exact_mod_cast ht
  rw [(family_fractions t ht).1]
  change f (1/(t:ℝ)) = _
  unfold f
  have h0 : (t : ℝ) ≠ 0 := by linarith
  have h1 : 3*(t:ℝ)-1 ≠ 0 := by linarith
  have h2 : 3*(t:ℝ)-2 ≠ 0 := by linarith
  have h4 : 3*(t:ℝ)-4 ≠ 0 := by linarith
  have rearrange (a k : ℝ) : a-k*(1/(t:ℝ)) = (a*t-k)/t := by field_simp [h0]
  simp only [rearrange,show 3-1/(t:ℝ) = (3*t-1)/t by field_simp [h0]]
  field_simp [h0,h1,h2,h4]; ring

theorem scaled_bad_limit : Tendsto (fun t : ℕ => (t : ℝ)^2*familyBad t) atTop (𝓝 (20/27)) := by
  let f := fun x : ℝ => 20*(1-2*x)/((3-4*x)*(3-2*x)*(3-x))
  have hc : ContinuousAt f 0 := by unfold f; fun_prop (disch := norm_num)
  have hh := hc.tendsto.comp tendsto_one_div_atTop_nhds_zero_nat
  have h0 : f 0 = 20/27 := by norm_num [f]
  rw [h0] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 3] with t ht
  have h : 3 ≤ (t : ℝ) := by exact_mod_cast ht
  rw [(family_fractions t ht).2]
  change f (1/(t:ℝ)) = _
  unfold f
  have h0 : (t : ℝ) ≠ 0 := by linarith
  have h1 : 3*(t:ℝ)-1 ≠ 0 := by linarith
  have h2 : 3*(t:ℝ)-2 ≠ 0 := by linarith
  have h4 : 3*(t:ℝ)-4 ≠ 0 := by linarith
  have rearrange (a k : ℝ) : a-k*(1/(t:ℝ)) = (a*t-k)/t := by field_simp [h0]
  simp only [rearrange,show 3-1/(t:ℝ) = (3*t-1)/t by field_simp [h0]]
  field_simp [h0,h1,h2,h4]; ring

theorem quadratic_limit : Tendsto (fun t => familyBad t/(familyDistance t)^2) atTop (𝓝 (15/4)) := by
  have hh := scaled_bad_limit.div (scaled_distance_limit.pow 2) (by norm_num)
  norm_num at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 3] with t ht
  have h : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  change (t:ℝ)^2*familyBad t/((t:ℝ)*familyDistance t)^2 = _
  rw [mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 h)

end QuartetSoundness.Cyclic
