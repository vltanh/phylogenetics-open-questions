import PriorRegion.Defs

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace PriorRegion

theorem mix_endpoints (a b : ℝ) : mix 0 a b = a ∧ mix 1 a b = b := by
  simp [mix]

theorem mix_interval {l u w : ℝ} (hlu : l ≤ u) (hw : w ∈ Icc (0 : ℝ) 1) :
    mix w l u ∈ Icc l u := by
  constructor <;> dsimp [mix]
  · nlinarith [mul_nonneg hw.1 (sub_nonneg.mpr hlu)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr hlu)]

theorem chord_left {φ : ℝ → ℝ} {l u : ℝ} (hlu : l < u) :
    chord φ l u l = φ l := by
  dsimp [chord]
  field_simp [ne_of_gt (sub_pos.mpr hlu)]
  <;> ring

theorem chord_right {φ : ℝ → ℝ} {l u : ℝ} (hlu : l < u) :
    chord φ l u u = φ u := by
  dsimp [chord]
  field_simp [ne_of_gt (sub_pos.mpr hlu)]
  <;> ring

theorem convex_below_chord {φ : ℝ → ℝ} {l u x : ℝ} (hlu : l < u)
    (hc : ConvexOn ℝ (Icc l u) φ) (hx : x ∈ Icc l u) :
    φ x ≤ chord φ l u x := by
  have hd : 0 < u - l := sub_pos.mpr hlu
  have ha : 0 ≤ (u - x) / (u - l) := div_nonneg (sub_nonneg.mpr hx.2) hd.le
  have hb : 0 ≤ (x - l) / (u - l) := div_nonneg (sub_nonneg.mpr hx.1) hd.le
  have hab : (u - x) / (u - l) + (x - l) / (u - l) = 1 := by
    field_simp [hd.ne']; ring
  have hs := hc.2 ⟨le_rfl, hlu.le⟩ ⟨hlu.le, le_rfl⟩ ha hb hab
  simp only [smul_eq_mul] at hs
  have hm : ((u - x) / (u - l)) * l + ((x - l) / (u - l)) * u = x := by
    field_simp [hd.ne'] <;> ring
  rw [hm] at hs
  convert hs using 1
  unfold chord
  ring

theorem chord_affine {φ : ℝ → ℝ} {l u x : ℝ} (hlu : l < u) :
    chord φ l u x = φ l + ((φ u - φ l) / (u - l)) * (x - l) := by
  dsimp [chord]
  field_simp [ne_of_gt (sub_pos.mpr hlu)]
  <;> ring

/-- Necessity for arbitrary probability distributions, including nonatomic priors. -/
theorem integral_moment_bounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {φ : ℝ → ℝ} {l u : ℝ}
    (hlu : l < u) (hc : ConvexOn ℝ (Icc l u) φ)
    (hcont : ContinuousOn φ (Icc l u)) (hf : Integrable f μ)
    (hφ : Integrable (φ ∘ f) μ) (hs : ∀ᵐ ω ∂μ, f ω ∈ Icc l u) :
    (∫ ω, f ω ∂μ) ∈ Icc l u ∧
    φ (∫ ω, f ω ∂μ) ≤ (∫ ω, φ (f ω) ∂μ) ∧
    (∫ ω, φ (f ω) ∂μ) ≤ chord φ l u (∫ ω, f ω ∂μ) := by
  refine ⟨(convex_Icc l u).integral_mem isClosed_Icc hs hf,
    hc.map_integral_le hcont isClosed_Icc hs hf hφ, ?_⟩
  let d : ℝ := (φ u - φ l) / (u - l)
  have hi : Integrable (fun ω => φ l + d * (f ω - l)) μ :=
    (integrable_const _).add ((hf.sub (integrable_const _)).const_mul d)
  have hle : (∫ ω, φ (f ω) ∂μ) ≤ ∫ ω, φ l + d * (f ω - l) ∂μ := by
    apply integral_mono_ae hφ hi
    filter_upwards [hs] with ω hω
    simpa [chord_affine hlu, d] using convex_below_chord hlu hc hω
  convert hle using 1
  have hm : Integrable (fun ω => d * (f ω - l)) μ := (hf.sub (integrable_const _)).const_mul d
  rw [integral_add (f := fun _ : Ω => φ l) (g := fun ω => d * (f ω - l)) (integrable_const _) hm]
  simp only [integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_sub hf (integrable_const _)]
  simp [chord_affine hlu, d]

/-- Every point in the convex moment strip has a two-atom realization. -/
theorem two_atom_of_strip {φ : ℝ → ℝ} {l u x y : ℝ} (hlu : l < u)
    (hcont : ContinuousOn φ (Icc l u)) (hx : x ∈ Icc l u)
    (hy : φ x ≤ y ∧ y ≤ chord φ l u x) : TwoAtomMoments φ l u x y := by
  by_cases hxl : x = l
  · subst x
    have hy' : y = φ l := le_antisymm (hy.2.trans_eq (chord_left hlu)) hy.1
    exact ⟨l, ⟨le_rfl, hlu.le⟩, 0, ⟨le_rfl, zero_le_one⟩, by simp [mix], by simp [mix, hy']⟩
  have hlx : l < x := lt_of_le_of_ne hx.1 (Ne.symm hxl)
  let F : ℝ → ℝ := fun t => mix ((x - l) / (t - l)) (φ l) (φ t)
  have hF : ContinuousOn F (Icc x u) := by
    apply ContinuousOn.add
    · apply ContinuousOn.mul
      · apply ContinuousOn.sub continuousOn_const
        exact continuousOn_const.div (continuousOn_id.sub continuousOn_const)
          (fun t ht => ne_of_gt (sub_pos.mpr (hlx.trans_le ht.1)))
      · exact continuousOn_const
    · apply ContinuousOn.mul
      · exact continuousOn_const.div (continuousOn_id.sub continuousOn_const)
          (fun t ht => ne_of_gt (sub_pos.mpr (hlx.trans_le ht.1)))
      · exact hcont.mono (fun t ht => ⟨hx.1.trans ht.1, ht.2⟩)
  have hFx : F x = φ x := by simp [F, mix, ne_of_gt (sub_pos.mpr hlx)]
  have hFu : F u = chord φ l u x := by
    dsimp [F, mix, chord]
    field_simp [ne_of_gt (sub_pos.mpr hlu)]
    <;> ring
  obtain ⟨t, ht, hty⟩ := intermediate_value_Icc hx.2 hF (by simpa [hFx, hFu] using hy)
  have hlt : l < t := hlx.trans_le ht.1
  refine ⟨t, ⟨hlt.le, ht.2⟩, (x - l) / (t - l),
    ⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hlt).le,
      (div_le_one (sub_pos.mpr hlt)).2 (by linarith [ht.1])⟩, ?_, hty.symm⟩
  dsimp [mix]
  field_simp [ne_of_gt (sub_pos.mpr hlt)]
  <;> ring

theorem two_atom_moment_iff {φ : ℝ → ℝ} {l u x y : ℝ} (hlu : l < u)
    (hc : ConvexOn ℝ (Icc l u) φ) (hcont : ContinuousOn φ (Icc l u)) :
    TwoAtomMoments φ l u x y ↔ x ∈ Icc l u ∧ φ x ≤ y ∧ y ≤ chord φ l u x := by
  constructor
  · rintro ⟨t, ht, w, hw, rfl, rfl⟩
    have hx : mix w l t ∈ Icc l u :=
      ⟨(mix_interval ht.1 hw).1, (mix_interval ht.1 hw).2.trans ht.2⟩
    refine ⟨hx, ?_, ?_⟩
    · simpa [mix, smul_eq_mul] using hc.2 ⟨le_rfl, hlu.le⟩ ht
        (sub_nonneg.mpr hw.2) hw.1 (by ring)
    · have htφ := convex_below_chord hlu hc ht
      rw [chord_affine hlu] at htφ ⊢
      dsimp [mix]
      nlinarith [mul_nonneg hw.1 (sub_nonneg.mpr htφ)]
  · rintro ⟨hx, hy⟩
    exact two_atom_of_strip hlu hcont hx hy

theorem power_moment_iff {α l u x y : ℝ} (hα : 1 ≤ α) (hl : 0 ≤ l) (hlu : l < u) :
    TwoAtomMoments (fun z : ℝ => z ^ α) l u x y ↔
      x ∈ Icc l u ∧ x ^ α ≤ y ∧ y ≤ chord (fun z : ℝ => z ^ α) l u x := by
  apply two_atom_moment_iff hlu
  · exact (convexOn_rpow hα).subset (fun _ hz => hl.trans hz.1) (convex_Icc _ _)
  · exact (Real.continuous_rpow_const (zero_le_one.trans hα)).continuousOn

end PriorRegion
