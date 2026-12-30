module
public import QuartetMaximum.Fluctuation

@[expose] public section
namespace QuartetMaximum
open Filter Topology

theorem logarithmic_ratio :
    Tendsto (fun n : ℕ => (↑(n.log2+1) : ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  have logs : Tendsto (fun n : ℕ => Real.log (n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    have lim := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa [Function.comp_def] using lim.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have inv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  let upper (n : ℕ) : ℝ := (Real.log 2)⁻¹ * (Real.log n / n) + (n:ℝ)⁻¹
  have lim : Tendsto upper atTop (𝓝 0) :=
    by simpa [upper] using (logs.const_mul (Real.log 2)⁻¹).add inv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · exact Eventually.of_forall fun n => by positivity
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hnR : (0:ℝ)<n := by exact_mod_cast hn
    have pow : (2:ℝ)^n.log2 ≤ n := by
      rw [Nat.log2_eq_log_two]
      exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
    have log := Real.log_le_log (by positivity) pow
    rw [Real.log_pow] at log
    have logpos : 0<Real.log 2 := Real.log_pos (by norm_num)
    have h : (n.log2:ℝ) ≤ Real.log (n:ℝ)/Real.log 2 := (le_div_iff₀ logpos).mpr log
    have h' := div_le_div_of_nonneg_right (add_le_add_right h 1) hnR.le
    push_cast
    unfold upper
    rw [show (Real.log 2)⁻¹ * (Real.log ↑n / ↑n) + (↑n:ℝ)⁻¹ =
      (Real.log ↑n / Real.log 2 + 1) / ↑n by field_simp [hnR.ne',logpos.ne']]
    simpa [add_comm] using h'

theorem normalized_nonneg (n : ℕ) : 0≤relativeCorrection n := by
  unfold relativeCorrection
  exact div_nonneg (by exact_mod_cast correction_nonneg n) (sq_nonneg _)

theorem normalized_bound (n : ℕ) (hn : 0<n) :
    relativeCorrection n ≤ (24:ℝ)/5+(12:ℝ)/5 * (↑(n.log2+1)/(n:ℝ)) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have h : 5*(correction n:ℝ)≤24*(n:ℝ)^2+12*n*(↑(n.log2+1):ℝ) := by
    exact_mod_cast correction_upper n
  unfold relativeCorrection
  rw [div_le_iff₀ (by positivity : 0<(n:ℝ)^2)]
  field_simp [hnR.ne']
  nlinarith only [h]

theorem alternate_goes_to_infinity : Tendsto alternating atTop atTop := by
  have check (k : ℕ) : k+1≤alternating k := by
    induction k with
    | zero => decide
    | succ k ih => simp only [alternating];omega
  exact tendsto_atTop_mono (f:=id) (fun k => by exact (Nat.le_succ k).trans (check k)) tendsto_id

theorem alternating_normalized :
    Tendsto (relativeCorrection ∘ alternating) atTop (𝓝 ((24:ℝ)/5)) := by
  have inv : Tendsto (fun n : ℕ => (alternating n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp alternate_goes_to_infinity)
  have ht : Tendsto (fun n : ℕ => (24:ℝ)/5-((24:ℝ)/5)*(alternating n:ℝ)⁻¹) atTop
      (𝓝 ((24:ℝ)/5)) := by simpa using tendsto_const_nhds.sub (inv.const_mul ((24:ℝ)/5))
  apply ht.congr'
  filter_upwards with k
  have pos : 0 < alternating k := by cases k <;> simp [alternating]
  have kk : (alternating k : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  have eq : 5*(correction (alternating k):ℝ)=24*(alternating k:ℝ)*((alternating k:ℝ)-1) := by
    exact_mod_cast (alternating_exact k).1
  change 24 / 5 - 24 / 5 * (↑(alternating k):ℝ)⁻¹ =
    (correction (alternating k):ℝ)/(alternating k:ℝ)^2
  field_simp [kk]
  linarith only [eq]

/-- The quadratic fluctuation has both extremal subsequential limits. -/
theorem fluctuation_limits :
    liminf relativeCorrection atTop=0 ∧ limsup relativeCorrection atTop=(24:ℝ)/5 := by
  let upper (n : ℕ) : ℝ := (24:ℝ)/5+(12:ℝ)/5 * (↑(n.log2+1)/(n:ℝ))
  have converge : Tendsto upper atTop (𝓝 ((24:ℝ)/5)) := by
    simpa [upper] using tendsto_const_nhds.add (logarithmic_ratio.const_mul ((12:ℝ)/5))
  have leq : ∀ᶠ n in atTop, relativeCorrection n ≤ upper n :=
    (eventually_gt_atTop 0).mono fun n hn => normalized_bound n hn
  have above : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) relativeCorrection := by
    obtain ⟨b,hb⟩ := converge.isBoundedUnder_le
    apply isBoundedUnder_of_eventually_le (a:=b)
    have hu : ∀ᶠ n in (atTop:Filter ℕ), upper n ≤ b := eventually_map.mp hb
    filter_upwards [leq,hu] with n one two
    exact one.trans two
  have lowBound : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) relativeCorrection :=
    isBoundedUnder_of_eventually_ge (a:=0) (Eventually.of_forall normalized_nonneg)
  have high := limsup_le_limsup leq lowBound.isCoboundedUnder_le converge.isBoundedUnder_le
  rw [converge.limsup_eq] at high
  have altMap : (map alternating atTop).IsCoboundedUnder (· ≤ ·) relativeCorrection :=
    isCoboundedUnder_le_of_le _ (x:=0) normalized_nonneg
  have sharp := alternate_goes_to_infinity.limsup_comp_le_limsup altMap above
  rw [alternating_normalized.limsup_eq] at sharp
  have constL : liminf (fun _ : ℕ => (0:ℝ)) atTop = 0 :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)).liminf_eq
  have min := liminf_le_liminf (v:=fun _ : ℕ => (0:ℝ))
    (Eventually.of_forall normalized_nonneg) (isBoundedUnder_of_eventually_ge (a:=0)
      (Eventually.of_forall fun _ => le_rfl)) above.isCoboundedUnder_ge
  rw [constL] at min
  have powers : Tendsto (fun k : ℕ => 2^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)
  have pw : (relativeCorrection ∘ fun k : ℕ=>2^k) = fun _ : ℕ=>0 := by
    funext k
    simp [relativeCorrection,power_exact]
  have pwMap : (map (fun k : ℕ=>2^k) atTop).IsCoboundedUnder (· ≥ ·) relativeCorrection := by
    apply IsBoundedUnder.isCoboundedUnder_ge
    exact above.mono powers
  have minle := powers.liminf_le_liminf_comp pwMap lowBound
  rw [pw,constL] at minle
  exact ⟨le_antisymm minle min,le_antisymm high sharp⟩

end QuartetMaximum
