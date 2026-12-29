import Mathlib

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace PriorRegionChallenge

/-- Affine interpolation with weight `w` on the second point. -/
def mix (w a b : ℝ) : ℝ := (1 - w) * a + w * b

/-- The chord of a function over a nondegenerate interval. -/
def chord (φ : ℝ → ℝ) (l u x : ℝ) : ℝ :=
  ((u - x) * φ l + (x - l) * φ u) / (u - l)

/-- A concrete two-atom moment witness, with the first atom at the lower endpoint. -/
def TwoAtomMoments (φ : ℝ → ℝ) (l u x y : ℝ) : Prop :=
  ∃ t ∈ Icc l u, ∃ w ∈ Icc (0 : ℝ) 1,
    x = mix w l t ∧ y = mix w (φ l) (φ t)

/-- Ordered posterior coordinates: highest count, middle count, lowest count. -/
def posterior (x y : ℝ) : Fin 3 → ℝ :=
  ![y / (1 + x + y), x / (1 + x + y), 1 / (1 + x + y)]

/-- Three evidences normalized by their sum. -/
def normalize (a b c : ℝ) : Fin 3 → ℝ :=
  ![a / (a + b + c), b / (a + b + c), c / (a + b + c)]

/-- MSC quartet likelihood in the odds parameter `r = 3 exp(t) - 2`.
The common multinomial coefficient is omitted because it cancels from Bayes' rule. -/
def likelihood (count total r : ℝ) : ℝ := r ^ count / (r + 2) ^ total

def oddsCoordinate (b t : ℝ) : ℝ := (3 * Real.exp t - 2) ^ b

def branchCoordinate (b z : ℝ) : ℝ := Real.log ((z ^ (1 / b) + 2) / 3)

/-- The common density tilted by the lowest-count likelihood. -/
def tilt {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω) (h : Ω → NNReal) : Measure Ω :=
  ENNReal.ofReal (1 / (∫ ω, (h ω : ℝ) ∂π)) •
    π.withDensity (fun ω => (h ω : ℝ≥0∞))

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

theorem normalize_homogeneous {a b c k : ℝ} (hk : k ≠ 0) :
    normalize (k * a) (k * b) (k * c) = normalize a b c := by
  ext i
  fin_cases i <;> dsimp [normalize] <;>
    rw [show k * a + k * b + k * c = k * (a + b + c) by ring, mul_div_mul_left _ _ hk]

theorem normalize_to_odds {a b c : ℝ} (hc : c ≠ 0) :
    normalize a b c = posterior (b / c) (a / c) := by
  have h := normalize_homogeneous (a := a / c) (b := b / c) (c := 1) hc
  have ha : c * (a / c) = a := by field_simp [hc]
  have hb : c * (b / c) = b := by field_simp [hc]
  rw [ha, hb, mul_one] at h
  rw [h]
  ext i
  fin_cases i <;> simp [normalize, posterior, add_comm, add_left_comm, add_assoc]

theorem posterior_odds {x y : ℝ} (hD : 1 + x + y ≠ 0) :
    posterior x y 1 / posterior x y 2 = x ∧
    posterior x y 0 / posterior x y 2 = y := by
  constructor <;> dsimp [posterior] <;> field_simp [hD]

/-- Known unequal positive topology prior weights are removed by prior-odds correction. -/
theorem corrected_topology_odds {x y τ₀ τ₁ τ₂ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hτ₀ : 0 < τ₀) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) :
    let P := normalize (τ₀ * y) (τ₁ * x) τ₂
    (P 1 * τ₂) / (P 2 * τ₁) = x ∧ (P 0 * τ₂) / (P 2 * τ₀) = y := by
  have hD : 0 < τ₀ * y + τ₁ * x + τ₂ := by positivity
  dsimp only
  constructor <;> dsimp [normalize] <;> field_simp [hD.ne', hτ₀.ne', hτ₁.ne', hτ₂.ne']
  <;> ring

theorem posterior_valid {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∀ i, 0 ≤ posterior x y i) ∧
    (∑ i, posterior x y i) = 1 ∧ 0 < posterior x y 2 := by
  have hD : 0 < 1 + x + y := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [posterior] <;> positivity
  · simp [posterior, Fin.sum_univ_succ]
    field_simp [hD.ne']; ring
  · simpa [posterior] using one_div_pos.mpr hD

/-- The change of branch prior is genuine Bayes reweighting, not a free posterior assumption. -/
theorem integral_tilt {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    (h : Ω → NNReal) (hh : Measurable h) (hZ : 0 < ∫ ω, (h ω : ℝ) ∂π)
    (g : Ω → ℝ) :
    (∫ ω, g ω ∂tilt π h) =
      (∫ ω, (h ω : ℝ) * g ω ∂π) / (∫ ω, (h ω : ℝ) ∂π) := by
  rw [tilt, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    integral_withDensity_eq_integral_smul hh g]
  simp only [NNReal.smul_def, smul_eq_mul]
  ring

theorem tilt_probability {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    (h : Ω → NNReal) (hh : Measurable h) (hZ : 0 < ∫ ω, (h ω : ℝ) ∂π) :
    IsProbabilityMeasure (tilt π h) := by
  apply isProbabilityMeasure_iff_real.mpr
  have h1 := integral_tilt π h hh hZ (fun _ => (1 : ℝ))
  simpa [hZ.ne'] using h1

theorem tilt_support {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    (h : Ω → NNReal) {p : Ω → Prop} (hp : ∀ᵐ ω ∂π, p ω) :
    ∀ᵐ ω ∂tilt π h, p ω := by
  exact (Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous π _)).ae_le hp

theorem integrable_tilt {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    (h : Ω → NNReal) (hh : Measurable h) {g : Ω → ℝ}
    (hg : Integrable (fun ω => (h ω : ℝ) * g ω) π) : Integrable g (tilt π h) := by
  unfold tilt
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  apply (integrable_withDensity_iff_integrable_smul hh).2
  simpa only [NNReal.smul_def, smul_eq_mul] using hg

/-- Evidence ratios are moments under the explicitly constructed tilted probability measure. -/
theorem bayes_moments {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    (h : Ω → NNReal) (hh : Measurable h) (hZ : 0 < ∫ ω, (h ω : ℝ) ∂π)
    (z : Ω → ℝ) (φ : ℝ → ℝ) :
    normalize (∫ ω, (h ω : ℝ) * φ (z ω) ∂π)
      (∫ ω, (h ω : ℝ) * z ω ∂π) (∫ ω, (h ω : ℝ) ∂π) =
    posterior (∫ ω, z ω ∂tilt π h) (∫ ω, φ (z ω) ∂tilt π h) := by
  rw [normalize_to_odds hZ.ne', integral_tilt π h hh hZ, integral_tilt π h hh hZ]

set_option maxHeartbeats 1200000 in
/-- The exact support envelope for arbitrary continuous or discrete common priors. -/
theorem prior_region_necessity {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    (h : Ω → NNReal) (hh : Measurable h) (hZ : 0 < ∫ ω, (h ω : ℝ) ∂π)
    (z : Ω → ℝ) {α l u : ℝ} (hα : 1 ≤ α) (hl : 0 ≤ l) (hlu : l < u)
    (hz : Integrable z (tilt π h))
    (hp : Integrable (fun ω => (z ω) ^ α) (tilt π h))
    (hs : ∀ᵐ ω ∂π, z ω ∈ Icc l u) :
    TwoAtomMoments (fun t : ℝ => t ^ α) l u
      (∫ ω, z ω ∂tilt π h) (∫ ω, (z ω) ^ α ∂tilt π h) := by
  let μ := tilt π h
  letI : IsProbabilityMeasure μ := tilt_probability π h hh hZ
  let φ : ℝ → ℝ := fun t => t ^ α
  have hs' : ∀ᵐ ω ∂μ, z ω ∈ Icc l u := tilt_support π h hs
  have hc : ConvexOn ℝ (Icc l u) φ :=
    (convexOn_rpow hα).subset (fun _ hx => hl.trans hx.1) (convex_Icc _ _)
  have cont : ContinuousOn φ (Icc l u) :=
    (Real.continuous_rpow_const (zero_le_one.trans hα)).continuousOn
  have hm := integral_moment_bounds (f := z) (φ := φ) μ hlu hc cont hz hp hs'
  exact (power_moment_iff (x := ∫ ω, z ω ∂μ) (y := ∫ ω, φ (z ω) ∂μ) hα hl hlu).mpr hm

/-- Inverse Bayes: division by the positive lowest-count likelihood gives a prior witness. -/
theorem inverse_bayes_two_atoms {l t w H₀ H₁ : ℝ} (hH₀ : 0 < H₀) (hH₁ : 0 < H₁)
    (φ : ℝ → ℝ) :
    normalize (((1 - w) / H₀) * H₀ * φ l + (w / H₁) * H₁ * φ t)
      (((1 - w) / H₀) * H₀ * l + (w / H₁) * H₁ * t)
      (((1 - w) / H₀) * H₀ + (w / H₁) * H₁) =
    posterior (mix w l t) (mix w (φ l) (φ t)) := by
  have he₀ : ((1 - w) / H₀) * H₀ = 1 - w := div_mul_cancel₀ _ hH₀.ne'
  have he₁ : (w / H₁) * H₁ = w := div_mul_cancel₀ _ hH₁.ne'
  simp only [he₀, he₁]
  rw [show 1 - w + w = (1 : ℝ) by ring, normalize_to_odds one_ne_zero]
  simp [mix]

theorem inverse_prior_weights {w H₀ H₁ : ℝ} (hw : w ∈ Icc (0 : ℝ) 1)
    (hH₀ : 0 < H₀) (hH₁ : 0 < H₁) :
    0 ≤ (1 - w) / H₀ ∧ 0 ≤ w / H₁ ∧ 0 < (1 - w) / H₀ + w / H₁ := by
  have h0 : 0 ≤ (1 - w) / H₀ := div_nonneg (sub_nonneg.mpr hw.2) hH₀.le
  have h1 : 0 ≤ w / H₁ := div_nonneg hw.1 hH₁.le
  refine ⟨h0, h1, ?_⟩
  by_cases hw0 : w = 0
  · simpa [hw0] using one_div_pos.mpr hH₀
  · exact add_pos_of_nonneg_of_pos h0 (div_pos (lt_of_le_of_ne hw.1 (Ne.symm hw0)) hH₁)

theorem power_change_of_coordinates {r a b : ℝ} (hr : 0 ≤ r) (hb : b ≠ 0) :
    (r ^ b) ^ (a / b) = r ^ a := by
  rw [← Real.rpow_mul hr]
  congr 1
  field_simp

theorem likelihood_factor {r a b c n : ℝ} (hr : 0 < r) (hb : b ≠ 0) :
    likelihood (c + a) n r = likelihood c n r * (r ^ b) ^ (a / b) := by
  rw [power_change_of_coordinates hr.le hb]
  dsimp [likelihood]
  rw [Real.rpow_add hr]
  ring

theorem likelihood_positive {r c n : ℝ} (hr : 0 < r) : 0 < likelihood c n r := by
  unfold likelihood
  exact div_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos (by linarith) _)

theorem msc_likelihood_identity {r c n : ℝ} (hr : 0 < r) :
    (r / (r + 2)) ^ c * (1 / (r + 2)) ^ (n - c) = likelihood c n r := by
  have hd : 0 < r + 2 := by linarith
  rw [Real.div_rpow hr.le hd.le, Real.div_rpow zero_le_one hd.le, Real.one_rpow,
    Real.rpow_sub hd]
  unfold likelihood
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hd c), ne_of_gt (Real.rpow_pos_of_pos hd n)]
  <;> ring

theorem likelihood_le_one {r c n : ℝ} (hr : 1 ≤ r) (hc : 0 ≤ c) (hcn : c ≤ n) :
    likelihood c n r ≤ 1 := by
  have hr0 : 0 < r := by linarith
  have hd : 0 < r + 2 := by linarith
  have hp0 : 0 ≤ r / (r + 2) := div_nonneg hr0.le hd.le
  have hq0 : 0 ≤ 1 / (r + 2) := by positivity
  have hp1 : r / (r + 2) ≤ 1 := (div_le_one hd).2 (by linarith)
  have hq1 : 1 / (r + 2) ≤ 1 := (div_le_one hd).2 (by linarith)
  rw [← msc_likelihood_identity hr0]
  exact mul_le_one₀ (Real.rpow_le_one hp0 hp1 hc)
    (Real.rpow_nonneg hq0 _) (Real.rpow_le_one hq0 hq1 (sub_nonneg.mpr hcn))

theorem msc_odds_parameter {t : ℝ} :
    (3 * Real.exp t - 2) / ((3 * Real.exp t - 2) + 2) =
      1 - (2 / 3 : ℝ) * Real.exp (-t) := by
  rw [Real.exp_neg]
  field_simp [Real.exp_ne_zero]
  <;> ring

theorem ordered_posteriors {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    posterior x y 2 ≤ posterior x y 1 ∧ posterior x y 1 ≤ posterior x y 0 := by
  have hd : 0 ≤ 1 + x + y := by linarith
  exact ⟨div_le_div_of_nonneg_right hx hd, div_le_div_of_nonneg_right hy hd⟩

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

theorem oddsCoordinate_ge_one {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) :
    1 ≤ oddsCoordinate b t := by
  apply Real.one_le_rpow
  · have he : 1 ≤ Real.exp t := Real.one_le_exp_iff.mpr ht
    linarith
  · exact hb

theorem oddsCoordinate_gt_one {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    1 < oddsCoordinate b t := by
  apply Real.one_lt_rpow
  · have he : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    linarith
  · exact hb

theorem branchCoordinate_nonneg {b z : ℝ} (hb : 0 < b) (hz : 1 ≤ z) :
    0 ≤ branchCoordinate b z := by
  apply Real.log_nonneg
  have hr : 1 ≤ z ^ (1 / b) := Real.one_le_rpow hz (by positivity)
  linarith

theorem branchCoordinate_pos {b z : ℝ} (hb : 0 < b) (hz : 1 < z) :
    0 < branchCoordinate b z := by
  apply Real.log_pos
  have hr : 1 < z ^ (1 / b) := Real.one_lt_rpow hz (by positivity)
  linarith

theorem branchCoordinate_inverse {b z : ℝ} (hb : 0 < b) (hz : 1 ≤ z) :
    oddsCoordinate b (branchCoordinate b z) = z := by
  have hr : 1 ≤ z ^ (1 / b) := Real.one_le_rpow hz (by positivity)
  have hp : 0 < (z ^ (1 / b) + 2) / 3 := by linarith
  dsimp [oddsCoordinate, branchCoordinate]
  rw [Real.exp_log hp]
  have he : 3 * ((z ^ (1 / b) + 2) / 3) - 2 = z ^ (1 / b) := by ring
  rw [he, ← Real.rpow_mul (by linarith : 0 ≤ z)]
  have hexp : (1 / b) * b = 1 := by field_simp [hb.ne']
  rw [hexp, Real.rpow_one]

theorem branchCoordinate_interval {b T₀ T₁ z : ℝ} (hb : 0 < b)
    (hT₀ : 0 ≤ T₀) (hT : T₀ ≤ T₁)
    (hz : z ∈ Icc (oddsCoordinate b T₀) (oddsCoordinate b T₁)) :
    branchCoordinate b z ∈ Icc T₀ T₁ := by
  have hz1 : 1 ≤ z := (oddsCoordinate_ge_one hb.le hT₀).trans hz.1
  have hrz : 1 ≤ z ^ (1 / b) := Real.one_le_rpow hz1 (by positivity)
  have hp : 0 < (z ^ (1 / b) + 2) / 3 := by linarith
  have hbase₀ : 0 ≤ 3 * Real.exp T₀ - 2 := by
    have := Real.one_le_exp_iff.mpr hT₀
    linarith
  have hbase₁ : 0 ≤ 3 * Real.exp T₁ - 2 := by
    have := Real.one_le_exp_iff.mpr (hT₀.trans hT)
    linarith
  have hexp : b * (1 / b) = 1 := by field_simp [hb.ne']
  have hlow := Real.rpow_le_rpow (Real.rpow_nonneg hbase₀ b) hz.1 (by positivity : 0 ≤ 1 / b)
  have hupp := Real.rpow_le_rpow (by linarith : 0 ≤ z) hz.2 (by positivity : 0 ≤ 1 / b)
  dsimp [oddsCoordinate] at hlow hupp
  rw [← Real.rpow_mul hbase₀, hexp, Real.rpow_one] at hlow
  rw [← Real.rpow_mul hbase₁, hexp, Real.rpow_one] at hupp
  constructor
  · apply Real.exp_le_exp.mp
    rw [branchCoordinate, Real.exp_log hp]
    nlinarith
  · apply Real.exp_le_exp.mp
    rw [branchCoordinate, Real.exp_log hp]
    nlinarith

/-- Strict positivity of the transformed branch is preserved on taking expectations. -/
theorem strict_mean_gt_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {z : Ω → ℝ} (hz : Integrable z μ)
    (hs : ∀ᵐ ω ∂μ, 1 < z ω) : 1 < ∫ ω, z ω ∂μ := by
  have hle : 1 ≤ ∫ ω, z ω ∂μ := by
    simpa using integral_mono_ae (integrable_const (1 : ℝ)) hz (hs.mono fun _ h => h.le)
  have hne : (∫ ω, z ω ∂μ) ≠ 1 := by
    intro he
    have hae : (fun _ : Ω => (1 : ℝ)) =ᵐ[μ] z :=
      (integral_eq_iff_of_ae_le (integrable_const _) hz (hs.mono fun _ h => h.le)).1
        (by simp [he])
    obtain ⟨ω, hω, hstrict⟩ := (hae.and hs).exists
    exact (ne_of_lt hstrict) hω
  exact lt_of_le_of_ne hle (Ne.symm hne)

theorem positive_integral_region {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {z : Ω → ℝ} {α : ℝ} (hα : 1 < α)
    (hz : Integrable z μ) (hp : Integrable (fun ω => (z ω) ^ α) μ)
    (hs : ∀ᵐ ω ∂μ, 1 < z ω) :
    1 < (∫ ω, z ω ∂μ) ∧ (∫ ω, z ω ∂μ) ^ α ≤ (∫ ω, (z ω) ^ α ∂μ) := by
  have hx := strict_mean_gt_one μ hz hs
  rcases unbounded_integral_region μ hα hz hp (hs.mono fun _ h => h.le) with h | h
  · exact False.elim ((ne_of_gt hx) h.1)
  · exact h

theorem positive_tied_top_attainment {b x : ℝ} (hb : 0 < b) (hx : 1 < x) :
    ∃ t, 0 < t ∧
      posterior (oddsCoordinate b t) (oddsCoordinate b t) = posterior x x := by
  exact ⟨branchCoordinate b x, branchCoordinate_pos hb hx,
    by rw [branchCoordinate_inverse hb hx.le]⟩

theorem positive_tied_bottom_attainment {a y : ℝ} (ha : 0 < a) (hy : 1 < y) :
    ∃ t, 0 < t ∧ posterior 1 (oddsCoordinate a t) = posterior 1 y := by
  exact ⟨branchCoordinate a y, branchCoordinate_pos ha hy,
    by rw [branchCoordinate_inverse ha hy.le]⟩

theorem posterior_injective {x y x' y' : ℝ}
    (hD : 1 + x + y ≠ 0) (hD' : 1 + x' + y' ≠ 0)
    (h : posterior x y = posterior x' y') : x = x' ∧ y = y' := by
  have hx := congrArg (fun P : Fin 3 → ℝ => P 1 / P 2) h
  have hy := congrArg (fun P : Fin 3 → ℝ => P 0 / P 2) h
  rw [(posterior_odds hD).1, (posterior_odds hD').1] at hx
  rw [(posterior_odds hD).2, (posterior_odds hD').2] at hy
  exact ⟨hx, hy⟩

/-- A point prior can realize a vector exactly when its odds lie on the power curve. -/
theorem point_prior_iff {α x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) :
    (∃ z, 1 ≤ z ∧ posterior x y = posterior z (z ^ α)) ↔ y = x ^ α := by
  constructor
  · rintro ⟨z, hz, hp⟩
    have hD : 1 + x + y ≠ 0 := ne_of_gt (by linarith : 0 < 1 + x + y)
    have hp0 : 0 ≤ z ^ α := Real.rpow_nonneg (by linarith) _
    have hD' : 1 + z + z ^ α ≠ 0 := ne_of_gt (by linarith : 0 < 1 + z + z ^ α)
    rcases posterior_injective hD hD' hp with ⟨h₁, h₂⟩
    simpa [h₁] using h₂
  · intro he
    exact ⟨x, hx, by rw [he]⟩

end PriorRegionChallenge
