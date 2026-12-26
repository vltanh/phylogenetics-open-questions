module
public import BOne.YuleFringes
public import BOne.TollBounds

public noncomputable section
open scoped BigOperators
open Finset Filter
namespace BOne

private theorem yule_mass_sum (n : ℕ) (hn : 2 ≤ n) (N : ℕ) :
    (∑ j ∈ range N, (limitMass .yule (j+n) : ℝ)) = (2 : ℝ)/n - 2/(N+n : ℕ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, limitMass]
    push_cast
    have ha : (n : ℝ) ≠ 0 := by positivity
    have hb : (N : ℝ) + n ≠ 0 := by positivity
    have hc : (N : ℝ) + n + 1 ≠ 0 := by positivity
    rw [show (N : ℝ)+1+n = N+n+1 by ring]
    field_simp
    <;> ring

theorem yule_mass_hasSum (n : ℕ) (hn : 2 ≤ n) :
    HasSum (fun j : ℕ => (limitMass .yule (j+n) : ℝ)) (2/n) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun j => by rw [limitMass]; positivity) _).mpr
  have ht : Tendsto (fun N : ℕ => ((N+n : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (f := fun N : ℕ => (N : ℝ))
      (fun N => by exact_mod_cast Nat.le_add_right N n) tendsto_natCast_atTop_atTop
  have hi := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp ht
  have hd := (tendsto_const_nhds (x := (2 : ℝ)/n)).sub (hi.const_mul 2)
  simpa only [yule_mass_sum n hn, Function.comp_apply, mul_zero, sub_zero, div_eq_mul_inv] using hd

private theorem yule_summable (n : ℕ) (hn : 2 ≤ n) :
    Summable (fun j : ℕ => ((limitMass .yule (j+n) * tau .yule (j+n) : ℚ) : ℝ)) := by
  apply Summable.of_nonneg_of_le _ _ (yule_mass_hasSum n hn).summable
  · intro j
    have ht := tau_nonneg .yule (j+n)
    rw [limitMass]
    positivity
  · intro j
    have hm : 0 ≤ (limitMass .yule (j+n) : ℝ) := by rw [limitMass]; positivity
    rw [Rat.cast_mul]
    exact mul_le_of_le_one_right hm (by exact_mod_cast tau_le_one .yule (j+n) (by omega))

theorem yule_mean_partial (n : ℕ) (hn : 2 ≤ n) :
    (mean .yule n : ℝ) / n =
      ∑ j ∈ range (n-2), ((limitMass .yule (j+2) * tau .yule (j+2) : ℚ) : ℝ) := by
  exact_mod_cast (by
    rw [yule_mean_normalized n hn, sum_Ico_eq_sum_range]
    simp only [Nat.add_comm 2] :
      mean .yule n / n = ∑ j ∈ range (n-2), limitMass .yule (j+2) * tau .yule (j+2))

theorem limiting_mean_yule :
    Tendsto (fun n : ℕ => (mean .yule n : ℝ)/n) atTop (nhds (slope .yule)) := by
  have h := (yule_summable 2 (by decide)).tendsto_sum_tsum_nat
  have hs : Tendsto (fun n : ℕ => n-2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b+2, fun n hn => by omega⟩
  apply (h.comp hs).congr'
  exact eventually_atTop.mpr ⟨2, fun n hn => (yule_mean_partial n hn).symm⟩

theorem yule_mean_error (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ (n : ℝ)*slope .yule - mean .yule n ∧
    (n : ℝ)*slope .yule - mean .yule n ≤ 2/(Nat.clog 2 n : ℝ) := by
  have htail : slope .yule - (mean .yule n : ℝ)/n =
      ∑' j : ℕ, ((limitMass .yule (j+n) * tau .yule (j+n) : ℚ) : ℝ) := by
    rw [yule_mean_partial n hn]
    have h := (yule_summable 2 (by decide)).sum_add_tsum_nat_add (n-2)
    have he : ∀ j : ℕ, j+(n-2)+2 = j+n := by omega
    simp only [he] at h
    change _ - _ = _
    unfold slope
    linarith
  have hlo : 0 ≤ slope .yule - (mean .yule n : ℝ)/n := by
    rw [htail]
    apply tsum_nonneg
    intro j
    rw [Rat.cast_mul, limitMass]
    have h := tau_nonneg .yule (j+n)
    positivity
  have hhi : slope .yule - (mean .yule n : ℝ)/n ≤
      ((Nat.clog 2 n : ℝ)⁻¹)*(2/n) := by
    rw [htail, ← (yule_mass_hasSum n hn).tsum_eq,
      ← (yule_mass_hasSum n hn).summable.tsum_mul_left]
    have h := ((yule_mass_hasSum n hn).summable.mul_left (Nat.clog 2 n : ℝ)⁻¹)
    refine (yule_summable n hn).tsum_le_tsum (fun j => ?_) h
    rw [Rat.cast_mul, mul_comm ((Nat.clog 2 n : ℝ)⁻¹)]
    have hm : 0 ≤ (limitMass .yule (j+n) : ℝ) := by rw [limitMass]; positivity
    have ht := tau_le_inv_clog .yule (j+n) (by omega)
    have hc : (Nat.clog 2 n : ℝ) ≤ Nat.clog 2 (j+n) := by
      exact_mod_cast Nat.clog_mono_right 2 (show n ≤ j+n by omega)
    have ht' : (tau .yule (j+n) : ℝ) ≤ (Nat.clog 2 (j+n) : ℝ)⁻¹ := by
      have hcast := (Rat.cast_le (K := ℝ)).mpr ht
      simpa only [Rat.cast_inv, Rat.cast_natCast] using hcast
    refine mul_le_mul_of_nonneg_left (ht'.trans
      (inv_anti₀ (by exact_mod_cast Nat.clog_pos (by decide) hn) hc)) hm
  have hn' : 0 < (n : ℝ) := by positivity
  constructor
  · have h := mul_nonneg hn'.le hlo
    rw [mul_sub, mul_div_cancel₀ _ hn'.ne'] at h
    exact h
  · have h := mul_le_mul_of_nonneg_left hhi hn'.le
    rw [mul_sub, mul_div_cancel₀ _ hn'.ne'] at h
    convert h using 1
    field_simp

end BOne
