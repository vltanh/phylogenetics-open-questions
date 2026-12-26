import TauCone.Defs

set_option autoImplicit false

namespace TauCone

theorem phi_collapse_identity (a b : ℕ) (u : ℝ) :
    phi (a+b+1) u - phi (a+1) u * phi (b+1) u =
      u*(1-u)*(u^a-(1-u)^a)*(u^b-(1-u)^b) := by
  simp only [phi, pow_add, pow_succ]
  ring

theorem phi_collapse (a b : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    phi (a+1) u * phi (b+1) u ≤ phi (a+b+1) u := by
  have hv : 0 ≤ 1-u := by linarith
  have hprod : 0 ≤ (u^a-(1-u)^a)*(u^b-(1-u)^b) := by
    by_cases h : u ≤ 1-u
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ hu h a))
        (sub_nonpos.mpr (pow_le_pow_left₀ hu h b))
    · exact mul_nonneg
        (sub_nonneg.mpr (pow_le_pow_left₀ hv (le_of_lt (lt_of_not_ge h)) a))
        (sub_nonneg.mpr (pow_le_pow_left₀ hv (le_of_lt (lt_of_not_ge h)) b))
  have hh := mul_nonneg (mul_nonneg hu hv) hprod
  rw [← mul_assoc, ← phi_collapse_identity] at hh
  linarith

theorem phi_nonneg (a : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ phi a u := by
  have hv : 0 ≤ 1-u := by linarith
  unfold phi
  positivity

theorem block_product_bound (es : List ℕ) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    blockProduct es u ≤ phi (es.sum+1) u := by
  induction es with
  | nil => simp [blockProduct, phi]
  | cons a es ih =>
    have hm := mul_le_mul_of_nonneg_left ih (phi_nonneg (a+1) hu hu1)
    exact hm.trans (by simpa [List.sum_cons] using phi_collapse a es.sum hu hu1)

theorem block_product_continuous (es : List ℕ) : Continuous (blockProduct es) := by
  induction es with
  | nil => exact continuous_const
  | cons a es ih =>
    exact ((continuous_id.pow (a+1)).add
      ((continuous_const.sub continuous_id).pow (a+1))).mul ih

theorem integral_phi (a : ℕ) :
    (∫ u in (0:ℝ)..1, phi a u) = 2/((a:ℝ)+1) := by
  have hpow : (∫ u in (0:ℝ)..1, u^a) = 1/((a:ℝ)+1) := by
    simp [integral_pow]
  have hflip : (∫ u in (0:ℝ)..1, (1-u)^a) = 1/((a:ℝ)+1) := by
    calc
      _ = ∫ u in (0:ℝ)..1, u^a := by
        simpa using intervalIntegral.integral_comp_sub_left
          (fun u : ℝ => u^a) (a:=0) (b:=1) 1
      _ = _ := hpow
  have h1 : IntervalIntegrable (fun u : ℝ => u^a) MeasureTheory.volume 0 1 :=
    (continuous_id.pow a).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun u : ℝ => (1-u)^a) MeasureTheory.volume 0 1 :=
    ((continuous_const.sub continuous_id).pow a).intervalIntegrable 0 1
  simp only [phi]
  rw [intervalIntegral.integral_add h1 h2, hpow, hflip]
  ring

theorem integral_block_product_bound (es : List ℕ) :
    (∫ u in (0:ℝ)..1, blockProduct es u) ≤ 2/((es.sum:ℝ)+2) := by
  have hphi : Continuous (phi (es.sum+1)) :=
    (continuous_id.pow (es.sum+1)).add ((continuous_const.sub continuous_id).pow (es.sum+1))
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (0:ℝ) ≤ 1)
    ((block_product_continuous es).intervalIntegrable 0 1)
    (hphi.intervalIntegrable 0 1)
    (fun u hu => block_product_bound es hu.1 hu.2)
  simpa only [integral_phi, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
    using h

theorem root_cut_bound (n : ℕ) (es : List ℕ) (hn : 2 ≤ n) :
    rootCutProbability n es ≤ cutBound n es.sum := by
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < ((n:ℝ)-1)/((n:ℝ)+1) := div_pos (by linarith) (by positivity)
  have hs : (es.sum:ℝ)+2 ≠ 0 := by positivity
  have hn1 : (n:ℝ)+1 ≠ 0 := by positivity
  have hn2 : (n:ℝ)-1 ≠ 0 := by linarith
  unfold rootCutProbability
  calc
    _ ≤ (2/((es.sum:ℝ)+2) - 2/((n:ℝ)+1)) /
        (((n:ℝ)-1)/((n:ℝ)+1)) :=
      div_le_div_of_nonneg_right (sub_le_sub_right (integral_block_product_bound es) _) hd.le
    _ = cutBound n es.sum := by
      unfold cutBound
      field_simp [hs, hn1, hn2]
      <;> ring

theorem singleton_excess_product (k r : ℕ) (u : ℝ) :
    blockProduct (k :: List.replicate r 0) u = phi (k+1) u := by
  have hz : blockProduct (List.replicate r 0) u = 1 := by
    induction r with
    | zero => rfl
    | succ r ih => simp [List.replicate_succ, blockProduct, phi, ih]
  simp [blockProduct, hz]

theorem root_cut_sharp (n k r : ℕ) (hn : 2 ≤ n) :
    rootCutProbability n (k :: List.replicate r 0) = cutBound n k := by
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n:ℝ)+1 ≠ 0 := by positivity
  have hn2 : (n:ℝ)-1 ≠ 0 := by linarith
  have hk : (k:ℝ)+2 ≠ 0 := by positivity
  unfold rootCutProbability
  simp_rw [singleton_excess_product]
  rw [integral_phi]
  simp only [Nat.cast_add, Nat.cast_one]
  unfold cutBound
  field_simp [hn1, hn2, hk]
  <;> ring

end TauCone
