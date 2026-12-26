import PriorRegion.Posterior

noncomputable section
open Set MeasureTheory Filter
namespace PriorRegion

/-- A simple lower bound on the power-function endpoint chord. -/
theorem power_chord_lower {α u x : ℝ} (hα : 1 < α) (hu : 1 < u) (hx : 1 ≤ x) :
    1 + (x - 1) * u ^ (α - 1) ≤ chord (fun z : ℝ => z ^ α) 1 u x := by
  have hp : 1 ≤ u ^ (α - 1) := Real.one_le_rpow hu.le (by linarith)
  have he : u ^ α = u ^ (α - 1) * u := by
    calc
      u ^ α = u ^ ((α - 1) + 1) := by congr 1; ring
      _ = u ^ (α - 1) * u := by rw [Real.rpow_add (by linarith : 0 < u)]; simp
  rw [chord_affine hu]
  simp only [Real.one_rpow]
  have hsec : u ^ (α - 1) ≤ (u ^ α - 1) / (u - 1) := by
    apply (le_div_iff₀ (by linarith : 0 < u - 1)).2
    rw [he]
    nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hsec)]

theorem unbounded_two_atom_exists {α x y : ℝ} (hα : 1 < α) (hx : 1 < x)
    (hy : x ^ α ≤ y) : ∃ u, 1 < u ∧ TwoAtomMoments (fun z : ℝ => z ^ α) 1 u x y := by
  obtain ⟨B, hB⟩ := tendsto_atTop_atTop.mp
    (tendsto_rpow_atTop (by linarith : 0 < α - 1)) ((y - 1) / (x - 1))
  let u : ℝ := max x B
  have hxu : x ≤ u := le_max_left _ _
  have hu : 1 < u := hx.trans_le hxu
  have hp : (y - 1) / (x - 1) ≤ u ^ (α - 1) := hB u (le_max_right _ _)
  have hpy : y ≤ 1 + (x - 1) * u ^ (α - 1) := by
    have h := (div_le_iff₀ (by linarith : 0 < x - 1)).1 hp
    nlinarith
  refine ⟨u, hu, two_atom_of_strip hu
    (Real.continuous_rpow_const (by linarith : 0 ≤ α)).continuousOn
    ⟨hx.le, hxu⟩ ⟨hy, hpy.trans (power_chord_lower hα hu hx.le)⟩⟩

/-- The two supporting branch lengths can both be strictly positive. -/
theorem positive_two_atom_exists {α x y : ℝ} (hα : 1 < α) (hx : 1 < x)
    (hy : x ^ α ≤ y) :
    ∃ l u, 1 < l ∧ l < u ∧ TwoAtomMoments (fun z : ℝ => z ^ α) l u x y := by
  let l : ℝ := (1 + x) / 2
  have hl : 1 < l := by dsimp [l]; linarith
  have hlx : l < x := by dsimp [l]; linarith
  obtain ⟨B, hB⟩ := tendsto_atTop_atTop.mp
    (tendsto_rpow_atTop (by linarith : 0 < α - 1)) ((y - l ^ α) / (x - l))
  let u : ℝ := max x B
  have hxu : x ≤ u := le_max_left _ _
  have hlu : l < u := hlx.trans_le hxu
  have hpow : l ^ (α - 1) ≤ u ^ (α - 1) :=
    Real.rpow_le_rpow (by linarith) hlu.le (by linarith)
  have hel : l ^ α = l ^ (α - 1) * l := by
    calc
      l ^ α = l ^ ((α - 1) + 1) := by congr 1; ring
      _ = l ^ (α - 1) * l := by rw [Real.rpow_add (by linarith : 0 < l)]; simp
  have heu : u ^ α = u ^ (α - 1) * u := by
    calc
      u ^ α = u ^ ((α - 1) + 1) := by congr 1; ring
      _ = u ^ (α - 1) * u := by rw [Real.rpow_add (by linarith : 0 < u)]; simp
  have hsec : u ^ (α - 1) ≤ (u ^ α - l ^ α) / (u - l) := by
    apply (le_div_iff₀ (sub_pos.mpr hlu)).2
    rw [hel, heu]
    nlinarith [mul_nonneg (by linarith : 0 ≤ l) (sub_nonneg.mpr hpow)]
  have hb := (div_le_iff₀ (sub_pos.mpr hlx)).1 (hB u (le_max_right _ _))
  have hupper : y ≤ chord (fun z : ℝ => z ^ α) l u x := by
    rw [chord_affine hlu]
    nlinarith [mul_nonneg (sub_pos.mpr hlx).le (sub_nonneg.mpr hsec)]
  exact ⟨l, u, hl, hlu, two_atom_of_strip hlu
    (Real.continuous_rpow_const (by linarith : 0 ≤ α)).continuousOn
    ⟨hlx.le, hxu⟩ ⟨hy, hupper⟩⟩

/-- Complete unrestricted image; the star point is the only point with first moment one. -/
theorem unbounded_moment_iff {α x y : ℝ} (hα : 1 < α) :
    (∃ u, 1 < u ∧ TwoAtomMoments (fun z : ℝ => z ^ α) 1 u x y) ↔
      (x = 1 ∧ y = 1) ∨ (1 < x ∧ x ^ α ≤ y) := by
  constructor
  · rintro ⟨u, hu, hm⟩
    have h := (power_moment_iff hα.le (by norm_num : (0 : ℝ) ≤ 1) hu).1 hm
    by_cases hx : x = 1
    · left
      refine ⟨hx, ?_⟩
      rcases hm with ⟨t, ht, w, hw, hm₁, hm₂⟩
      have hzero : w * (t - 1) = 0 := by rw [hx] at hm₁; dsimp [mix] at hm₁; nlinarith
      rcases mul_eq_zero.mp hzero with hw0 | ht0
      · simpa [mix, hw0] using hm₂
      · have ht1 : t = 1 := by linarith
        simpa [mix, ht1] using hm₂
    · exact Or.inr ⟨lt_of_le_of_ne h.1.1 (Ne.symm hx), h.2.1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hx, hy⟩)
    · exact ⟨2, by norm_num, 1, by norm_num, 0, by norm_num, by simp [mix], by simp [mix]⟩
    · exact unbounded_two_atom_exists hα hx hy

/-- The same lower region holds for arbitrary distributions, not only finite priors. -/
theorem unbounded_integral_region {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {z : Ω → ℝ} {α : ℝ} (hα : 1 < α)
    (hz : Integrable z μ) (hp : Integrable (fun ω => (z ω) ^ α) μ)
    (hs : ∀ᵐ ω ∂μ, 1 ≤ z ω) :
    ((∫ ω, z ω ∂μ) = 1 ∧ (∫ ω, (z ω) ^ α ∂μ) = 1) ∨
      (1 < (∫ ω, z ω ∂μ) ∧ (∫ ω, z ω ∂μ) ^ α ≤ (∫ ω, (z ω) ^ α ∂μ)) := by
  have hx : 1 ≤ ∫ ω, z ω ∂μ := by
    simpa using integral_mono_ae (integrable_const (1 : ℝ)) hz hs
  have hj : (∫ ω, z ω ∂μ) ^ α ≤ (∫ ω, (z ω) ^ α ∂μ) :=
    (convexOn_rpow hα.le).map_integral_le
      (Real.continuous_rpow_const (by linarith : 0 ≤ α)).continuousOn isClosed_Ici
      (hs.mono fun _ h => le_trans zero_le_one h) hz hp
  by_cases he : (∫ ω, z ω ∂μ) = 1
  · left
    refine ⟨he, ?_⟩
    have hzero : (∫ ω, z ω - 1 ∂μ) = 0 := by rw [integral_sub hz (integrable_const _)]; simp [he]
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (hs.mono fun _ h => sub_nonneg.mpr h) (hz.sub (integrable_const _))).1 hzero
    calc
      (∫ ω, (z ω) ^ α ∂μ) = ∫ _ω, (1 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hae] with ω hω
        have : z ω = 1 := sub_eq_zero.mp hω
        simp [this]
      _ = 1 := by simp
  · exact Or.inr ⟨lt_of_le_of_ne hx (Ne.symm he), hj⟩

theorem posterior_uniform : posterior 1 1 = fun _ => (1 / 3 : ℝ) := by
  ext i
  fin_cases i <;> norm_num [posterior]

theorem posterior_tied_top (x : ℝ) : posterior x x 0 = posterior x x 1 := by
  simp [posterior]

theorem posterior_tied_bottom (y : ℝ) : posterior 1 y 1 = posterior 1 y 2 := by
  simp [posterior]

end PriorRegion
