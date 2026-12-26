import FourLeaf.Complete

namespace FourLeaf
open scoped BigOperators
open Filter

private theorem normalization_identity (T : Tree) (hn : 3<(leaves T : ℝ)) :
    normalized T = density T *
      ((1-(leaves T : ℝ)⁻¹)*(1-2*(leaves T : ℝ)⁻¹)*(1-3*(leaves T : ℝ)⁻¹)) := by
  have h₀ : (leaves T : ℝ)≠0 := by linarith
  have h₁ : (leaves T : ℝ)-1≠0 := by linarith
  have h₂ : (leaves T : ℝ)-2≠0 := by linarith
  have h₃ : (leaves T : ℝ)-3≠0 := by linarith
  unfold normalized density
  field_simp [h₀,h₁,h₂,h₃]
  <;> ring

private theorem limit_upper {P : Tree → Prop} {c a : ℝ} (hc : 0≤ c)
    (hleaf : ∀T, P T → 0< leaves T)
    (hbound : ∀T, P T → 24*copies T≤ c*((leaves T : ℝ)^4-(leaves T : ℝ)))
    (ha : a∈limitDensitiesOf P) : a≤ c := by
  obtain ⟨T,hT,hsize,hdensity⟩ := ha
  have hn : Tendsto (fun h => (leaves (T h) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).comp hsize
  have hz : Tendsto (fun h => (leaves (T h) : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hn
  have hfactor : Tendsto (fun h =>
      (1-(leaves (T h) : ℝ)⁻¹)*(1-2*(leaves (T h) : ℝ)⁻¹)*(1-3*(leaves (T h) : ℝ)⁻¹))
      atTop (nhds 1) := by
    convert ((tendsto_const_nhds.sub hz).mul (tendsto_const_nhds.sub
      (tendsto_const_nhds.mul hz))).mul (tendsto_const_nhds.sub
      (tendsto_const_nhds.mul hz)) using 1 <;> norm_num
  have heq : (fun h => normalized (T h)) =ᶠ[atTop] (fun h => density (T h)*
      ((1-(leaves (T h) : ℝ)⁻¹)*(1-2*(leaves (T h) : ℝ)⁻¹)*(1-3*(leaves (T h) : ℝ)⁻¹))) := by
    filter_upwards [hn.eventually (eventually_gt_atTop (3:ℝ))] with h hh
    exact normalization_identity (T h) hh
  have hnorm : Tendsto (fun h => normalized (T h)) atTop (nhds a) := by
    simpa using (hdensity.mul hfactor).congr' heq.symm
  apply le_of_tendsto hnorm
  apply Eventually.of_forall
  intro h
  have hl : 0<(leaves (T h) : ℝ) := by exact_mod_cast hleaf (T h) (hT h)
  unfold normalized
  apply (div_le_iff₀ (pow_pos hl 4)).mpr
  calc 24*copies (T h) ≤ c*((leaves (T h) : ℝ)^4-(leaves (T h) : ℝ)) := hbound (T h) (hT h)
       _ ≤ c*(leaves (T h) : ℝ)^4 := mul_le_mul_of_nonneg_left (by linarith) hc

/-- Exact inducibility in four-ary trees. This is a greatest ordinary density limit. -/
theorem inducibility_four : IsGreatest (limitDensities 4) (4/7:ℝ) := by
  constructor
  · refine ⟨complete 4,fun h => complete_valid (by norm_num) (le_refl 4) h,?_,complete_four_limit⟩
    simpa only [complete_leaves] using
      (tendsto_pow_atTop_atTop_of_one_lt (show 1<(4:ℕ) by norm_num))
  · intro a ha
    exact limit_upper (by norm_num) (fun T hT => leaves_pos T hT)
      (fun T hT => finite_four_bound T hT) ha

/-- The answer stabilizes at maximum outdegree five, for every larger bound. -/
theorem inducibility_ge_five (d : ℕ) (hd : 5≤ d) :
    IsGreatest (limitDensities d) (18/31:ℝ) := by
  constructor
  · refine ⟨complete 5,fun h => complete_valid (by norm_num) hd h,?_,complete_five_limit⟩
    simpa only [complete_leaves] using
      (tendsto_pow_atTop_atTop_of_one_lt (show 1<(5:ℕ) by norm_num))
  · intro a ha
    exact limit_upper (by norm_num) (fun T hT => leaves_pos T hT)
      (fun T hT => finite_universal_bound d T hT) ha

/-- Even a branching bound that grows with the host size cannot improve the answer. -/
theorem unbounded_inducibility : IsGreatest allLimitDensities (18/31:ℝ) := by
  constructor
  · refine ⟨complete 5,fun h => ⟨5,complete_valid (by norm_num) (le_refl 5) h⟩,?_,complete_five_limit⟩
    simpa only [complete_leaves] using
      (tendsto_pow_atTop_atTop_of_one_lt (show 1<(5:ℕ) by norm_num))
  · intro a ha
    apply limit_upper (by norm_num) ?_ ?_ ha
    · intro T hT; obtain ⟨d,hd⟩ := hT; exact leaves_pos T hd
    · intro T hT; obtain ⟨d,hd⟩ := hT; exact finite_universal_bound d T hd

end FourLeaf
