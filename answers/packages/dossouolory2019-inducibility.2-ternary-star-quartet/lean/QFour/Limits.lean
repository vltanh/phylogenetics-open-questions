import QFour.Main

/-! The sharp finite theorem yields the usual asymptotic inducibility.
This file is a source-reviewed draft; no Lean compilation was run. -/

namespace QFour
open Filter

private noncomputable def normalized (T : Tree) : ℝ :=
  24*copies T/(leaves T : ℝ)^4

private theorem normalization_identity (T : Tree) (hn : 3<(leaves T : ℝ)) :
    normalized T=density T*
      ((1-(leaves T : ℝ)⁻¹)*(1-2*(leaves T : ℝ)⁻¹)*
        (1-3*(leaves T : ℝ)⁻¹)) := by
  have h₀ : (leaves T : ℝ)≠0 := by linarith
  have h₁ : (leaves T : ℝ)-1≠0 := by linarith
  have h₂ : (leaves T : ℝ)-2≠0 := by linarith
  have h₃ : (leaves T : ℝ)-3≠0 := by linarith
  unfold normalized density
  field_simp [h₀,h₁,h₂,h₃]
  <;> ring

private theorem normalized_bound (T : Tree) : normalized T≤(59/416:ℝ) := by
  have hnat : 1≤leaves T := leaves_pos T
  have hn : 1≤(leaves T : ℝ) := by exact_mod_cast hnat
  have hpos : 0<(leaves T : ℝ) := by linarith
  have hcor : 0≤(leaves T : ℝ)*(13*(leaves T : ℝ)-12) :=
    mul_nonneg hpos.le (by linarith)
  have h := tree_bound T
  unfold upper at h
  unfold normalized
  apply (div_le_iff₀ (pow_pos hpos 4)).mpr
  nlinarith only [h,hcor]

theorem density_limit_upper {a : ℝ} (ha : a∈limitDensities) : a≤(59/416:ℝ) := by
  obtain ⟨T,hsize,hdensity⟩ := ha
  have hn : Tendsto (fun h => (leaves (T h) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp hsize
  have hz : Tendsto (fun h => (leaves (T h) : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hn
  have hfactor : Tendsto (fun h =>
      (1-(leaves (T h) : ℝ)⁻¹)*(1-2*(leaves (T h) : ℝ)⁻¹)*
        (1-3*(leaves (T h) : ℝ)⁻¹)) atTop (nhds 1) := by
    convert ((tendsto_const_nhds.sub hz).mul
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hz))).mul
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hz)) using 1 <;> norm_num
  have heq : (fun h => normalized (T h)) =ᶠ[atTop]
      (fun h => density (T h)*
        ((1-(leaves (T h) : ℝ)⁻¹)*(1-2*(leaves (T h) : ℝ)⁻¹)*
          (1-3*(leaves (T h) : ℝ)⁻¹))) := by
    filter_upwards [hn.eventually (eventually_gt_atTop (3 : ℝ))] with h hh
    exact normalization_identity (T h) hh
  have hnorm : Tendsto (fun h => normalized (T h)) atTop (nhds a) := by
    simpa using (hdensity.mul hfactor).congr' heq.symm
  apply le_of_tendsto hnorm
  exact Eventually.of_forall (fun h => normalized_bound (T h))

theorem extremal_size_tendsto :
    Tendsto (fun h => leaves (extremalTree h)) atTop atTop := by
  have hp : Tendsto (fun h : ℕ => (3 : ℕ)^h) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  apply tendsto_atTop_mono (fun h => ?_) hp
  rw [extremal_leaves]
  omega

private theorem extremal_density_formula (h : ℕ)
    (hh : 3<(leaves (extremalTree h) : ℝ)) :
    density (extremalTree h)=
      ((59/416:ℝ)-((leaves (extremalTree h) : ℝ)⁻¹)^2+
        (12/13)*((leaves (extremalTree h) : ℝ)⁻¹)^3) /
      ((1-(leaves (extremalTree h) : ℝ)⁻¹)*
        (1-2*(leaves (extremalTree h) : ℝ)⁻¹)*
        (1-3*(leaves (extremalTree h) : ℝ)⁻¹)) := by
  have h₀ : (leaves (extremalTree h) : ℝ)≠0 := by linarith
  have h₁ : (leaves (extremalTree h) : ℝ)-1≠0 := by linarith
  have h₂ : (leaves (extremalTree h) : ℝ)-2≠0 := by linarith
  have h₃ : (leaves (extremalTree h) : ℝ)-3≠0 := by linarith
  unfold density
  rw [extremal_copies]
  unfold upper
  field_simp [h₀,h₁,h₂,h₃]
  <;> ring

theorem extremal_density_limit :
    Tendsto (fun h => density (extremalTree h)) atTop (nhds (59/416:ℝ)) := by
  have hn : Tendsto (fun h => (leaves (extremalTree h) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp
      extremal_size_tendsto
  have hz : Tendsto (fun h => (leaves (extremalTree h) : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hn
  let numerator : ℝ → ℝ := fun z => (59 / 416 : ℝ) - z^2 + (12 / 13) * z^3
  let denominator : ℝ → ℝ := fun z => (1 - z) * (1 - 2 * z) * (1 - 3 * z)
  let f : ℝ → ℝ := fun z => numerator z / denominator z
  have hnum : Continuous numerator := by
    dsimp only [numerator]
    fun_prop
  have hden : Continuous denominator := by
    dsimp only [denominator]
    fun_prop
  have hf : ContinuousAt f 0 :=
    hnum.continuousAt.div hden.continuousAt (by norm_num [denominator])
  have heq : (fun h => density (extremalTree h)) =ᶠ[atTop]
      (fun h => f ((leaves (extremalTree h) : ℝ)⁻¹)) := by
    filter_upwards [hn.eventually (eventually_gt_atTop (3 : ℝ))] with h hh
    exact extremal_density_formula h hh
  have hlim := hf.tendsto.comp hz
  have hval : f 0=(59/416:ℝ) := by norm_num [f, numerator, denominator]
  rw [hval] at hlim
  exact hlim.congr' heq.symm

/-- The exact answer to the ternary four-leaf inducibility question.
Both the universal upper bound and an attaining sequence are proved. -/
theorem ternary_inducibility : IsGreatest limitDensities (59/416:ℝ) := by
  constructor
  · exact ⟨extremalTree,extremal_size_tendsto,extremal_density_limit⟩
  · intro a ha
    exact density_limit_upper ha

end QFour
