module

public import SweepTracts.Average
public import SweepTracts.Rates

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts


open Filter Topology

private theorem block_size (w L b : ℝ) (k : ℕ)
    (hw : 1 < w) (hL : 16*Real.log w ≤ L) (hk : 16*Real.log w*b ≤ k) :
    ∃ m : ℕ, b*L ≤ k*m ∧ L ≤ 16*Real.log w*m ∧ (m:ℝ) ≤ L/(8*Real.log w) := by
  have h := Real.log_pos hw
  have h₀ : 0 < L := by linarith
  let m := ⌊L/(8*Real.log w)⌋₊
  have h₁ := (div_lt_iff₀ (by positivity : 0 < 8*Real.log w)).mp
    (Nat.lt_floor_add_one (L/(8*Real.log w)))
  have h₂ : L ≤ 16*Real.log w*m := by unfold m; linarith
  exact ⟨m,by apply le_of_mul_le_mul_left _ h; linarith only [mul_le_mul_of_nonneg_right hk h₀.le,
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) k),
    show 0 < Real.log w from h],h₂,Nat.floor_le (by positivity)⟩

private theorem error_bound (n B m k : ℕ) (w b q : ℝ)
    (hn : 0 < (n:ℝ)) (hL : 1 ≤ Real.log n) (hw : 1 < w) (hq : 0 < q)
    (hB : (B:ℝ) ≤ b * Real.log n) (hm : (m:ℝ) ≤ Real.log n/(8*Real.log w)) :
    let R := (n:ℝ)^(1/4:ℝ)
    remainder n B m k w R (1/R) q ≤
      (2*k*(2/(8*Real.log w)+1) + 2*(b+1)^2/q)*(Real.log n^2/R) := by
  let R := (n:ℝ)^(1/4:ℝ)
  have hR : 0 < R := by unfold R; positivity
  have hw' : 0 < w := by linarith
  have hw₀ := Real.log_pos hw
  have h₀ : R^4 = (n:ℝ) := by
    rw [show R=(n:ℝ)^(1/4:ℝ) from rfl,← Real.rpow_mul_natCast hn.le]
    norm_num
  have h₁ : w^(2*m) ≤ R := by
    rw [← Real.log_le_log_iff (by positivity) hR, Real.log_pow,Real.log_rpow hn]
    push_cast
    linarith only [(le_div_iff₀ (by positivity)).mp hm]
  have h₂ : 2*(m:ℝ)+1 ≤ (2/(8*Real.log w)+1)*Real.log n^2 := by
    have hl := le_mul_of_one_le_right (by linarith : 0 ≤ Real.log n) hL
    have hh := div_le_div_of_nonneg_right hl (by positivity : 0 ≤ 8*Real.log w)
    rw [add_mul,div_mul_eq_mul_div,sq,mul_div_assoc]
    linarith
  have h₃ : (B+1:ℝ)^2 ≤ (b+1)^2 * Real.log n^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  dsimp only [remainder,outlierBound]
  conv_rhs => rw [add_mul]
  refine add_le_add ?_ ?_
  · change 2*k*(((m:ℝ)+1)*(1/R)+m*(1/R)) ≤ 2*k*(2/(8*Real.log w)+1)*(Real.log n^2/R)
    rw [mul_assoc (2*(k:ℝ))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← add_mul,mul_one_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [h₂]) hR.le
  · change 2*(B+1:ℝ)^2*w^(2*m)*(R/n)/(1/R)/q ≤ 2*(b+1)^2/q*(Real.log n^2/R)
    have hp := mul_le_mul h₃ h₁ (by positivity) (by positivity)
    field_simp
    rw [← h₀]
    field_simp
    rw [h₀]
    linarith only [hp]

/-- `thm:window` Logarithmic block sizes with vanishing error. -/
theorem block_parameters (w b q δ : ℝ) (k : ℕ) (hw : 1 < w)
    (hq : 0 < q) (hδ : 0 < δ) (hk : 16*Real.log w*b ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, (B:ℝ) ≤ b * Real.log n →
      ∃ m : ℕ, B ≤ k*m ∧ Real.log n ≤ 16*Real.log w*m ∧
        let R := (n:ℝ)^(1/4:ℝ)
        remainder n B m k w R (1/R) q < δ := by
  have h₀ : Tendsto (fun x : ℝ => Real.log x ^ 2 / x^(1/4:ℝ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((2:ℕ):ℝ) (by norm_num : (0:ℝ)<1/4)).tendsto_div_nhds_zero
  have h₁ := (h₀.comp tendsto_natCast_atTop_atTop).const_mul
    (2*k*(2/(8*Real.log w)+1) + 2*(b+1)^2/q)
  rw [mul_zero] at h₁
  have h₂ := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h₁.eventually_lt_const hδ,h₂.eventually (eventually_ge_atTop 1),
    h₂.eventually (eventually_ge_atTop (16*Real.log w)),eventually_gt_atTop 0]
    with n h₃ h₄ h₅ hn B hB
  obtain ⟨m,hm,hm',hm''⟩ := block_size w (Real.log n) b k hw h₅ hk
  exact ⟨m,by exact_mod_cast hB.trans hm,hm',
    lt_of_le_of_lt (error_bound n B m k w b q (by exact_mod_cast hn) h₄ hw hq hB hm'') h₃⟩

end SweepTracts
