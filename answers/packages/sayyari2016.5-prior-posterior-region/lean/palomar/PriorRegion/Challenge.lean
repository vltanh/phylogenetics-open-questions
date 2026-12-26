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
  sorry

theorem mix_interval {l u w : ℝ} (hlu : l ≤ u) (hw : w ∈ Icc (0 : ℝ) 1) :
    mix w l u ∈ Icc l u := by
  sorry

theorem chord_left {φ : ℝ → ℝ} {l u : ℝ} (hlu : l < u) :
    chord φ l u l = φ l := by
  sorry

theorem chord_right {φ : ℝ → ℝ} {l u : ℝ} (hlu : l < u) :
    chord φ l u u = φ u := by
  sorry

theorem convex_below_chord {φ : ℝ → ℝ} {l u x : ℝ} (hlu : l < u)
    (hc : ConvexOn ℝ (Icc l u) φ) (hx : x ∈ Icc l u) :
    φ x ≤ chord φ l u x := by
  sorry

theorem chord_affine {φ : ℝ → ℝ} {l u x : ℝ} (hlu : l < u) :
    chord φ l u x = φ l + ((φ u - φ l) / (u - l)) * (x - l) := by
  sorry

theorem integral_moment_bounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {φ : ℝ → ℝ} {l u : ℝ}
    (hlu : l < u) (hc : ConvexOn ℝ (Icc l u) φ)
    (hcont : ContinuousOn φ (Icc l u)) (hf : Integrable f μ)
    (hφ : Integrable (φ ∘ f) μ) (hs : ∀ᵐ ω ∂μ, f ω ∈ Icc l u) :
    (∫ ω, f ω ∂μ) ∈ Icc l u ∧
    φ (∫ ω, f ω ∂μ) ≤ (∫ ω, φ (f ω) ∂μ) ∧
    (∫ ω, φ (f ω) ∂μ) ≤ chord φ l u (∫ ω, f ω ∂μ) := by
  sorry

theorem two_atom_of_strip {φ : ℝ → ℝ} {l u x y : ℝ} (hlu : l < u)
    (hcont : ContinuousOn φ (Icc l u)) (hx : x ∈ Icc l u)
    (hy : φ x ≤ y ∧ y ≤ chord φ l u x) : TwoAtomMoments φ l u x y := by
  sorry

theorem two_atom_moment_iff {φ : ℝ → ℝ} {l u x y : ℝ} (hlu : l < u)
    (hc : ConvexOn ℝ (Icc l u) φ) (hcont : ContinuousOn φ (Icc l u)) :
    TwoAtomMoments φ l u x y ↔ x ∈ Icc l u ∧ φ x ≤ y ∧ y ≤ chord φ l u x := by
  sorry

theorem power_moment_iff {α l u x y : ℝ} (hα : 1 ≤ α) (hl : 0 ≤ l) (hlu : l < u) :
    TwoAtomMoments (fun z : ℝ => z ^ α) l u x y ↔
      x ∈ Icc l u ∧ x ^ α ≤ y ∧ y ≤ chord (fun z : ℝ => z ^ α) l u x := by
  sorry

theorem normalize_homogeneous {a b c k : ℝ} (hk : k ≠ 0) :
    normalize (k * a) (k * b) (k * c) = normalize a b c := by
  sorry

theorem normalize_to_odds {a b c : ℝ} (hc : c ≠ 0) :
    normalize a b c = posterior (b / c) (a / c) := by
  sorry

theorem posterior_odds {x y : ℝ} (hD : 1 + x + y ≠ 0) :
    posterior x y 1 / posterior x y 2 = x ∧
    posterior x y 0 / posterior x y 2 = y := by
  sorry

theorem corrected_topology_odds {x y τ₀ τ₁ τ₂ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hτ₀ : 0 < τ₀) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) :
    let P := normalize (τ₀ * y) (τ₁ * x) τ₂
    (P 1 * τ₂) / (P 2 * τ₁) = x ∧ (P 0 * τ₂) / (P 2 * τ₀) = y := by
  sorry

theorem posterior_valid {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∀ i, 0 ≤ posterior x y i) ∧
    (∑ i, posterior x y i) = 1 ∧ 0 < posterior x y 2 := by
  sorry

theorem integral_tilt {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    (h : Ω → NNReal) (hh : Measurable h) (hZ : 0 < ∫ ω, (h ω : ℝ) ∂π)
    (g : Ω → ℝ) :
    (∫ ω, g ω ∂tilt π h) =
      (∫ ω, (h ω : ℝ) * g ω ∂π) / (∫ ω, (h ω : ℝ) ∂π) := by
  sorry

theorem tilt_probability {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    (h : Ω → NNReal) (hh : Measurable h) (hZ : 0 < ∫ ω, (h ω : ℝ) ∂π) :
    IsProbabilityMeasure (tilt π h) := by
  sorry

theorem tilt_support {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    (h : Ω → NNReal) {p : Ω → Prop} (hp : ∀ᵐ ω ∂π, p ω) :
    ∀ᵐ ω ∂tilt π h, p ω := by
  sorry

theorem integrable_tilt {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    (h : Ω → NNReal) (hh : Measurable h) {g : Ω → ℝ}
    (hg : Integrable (fun ω => (h ω : ℝ) * g ω) π) : Integrable g (tilt π h) := by
  sorry

theorem bayes_moments {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    (h : Ω → NNReal) (hh : Measurable h) (hZ : 0 < ∫ ω, (h ω : ℝ) ∂π)
    (z : Ω → ℝ) (φ : ℝ → ℝ) :
    normalize (∫ ω, (h ω : ℝ) * φ (z ω) ∂π)
      (∫ ω, (h ω : ℝ) * z ω ∂π) (∫ ω, (h ω : ℝ) ∂π) =
    posterior (∫ ω, z ω ∂tilt π h) (∫ ω, φ (z ω) ∂tilt π h) := by
  sorry

theorem prior_region_necessity {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    (h : Ω → NNReal) (hh : Measurable h) (hZ : 0 < ∫ ω, (h ω : ℝ) ∂π)
    (z : Ω → ℝ) {α l u : ℝ} (hα : 1 ≤ α) (hl : 0 ≤ l) (hlu : l < u)
    (hz : Integrable z (tilt π h))
    (hp : Integrable (fun ω => (z ω) ^ α) (tilt π h))
    (hs : ∀ᵐ ω ∂π, z ω ∈ Icc l u) :
    TwoAtomMoments (fun t : ℝ => t ^ α) l u
      (∫ ω, z ω ∂tilt π h) (∫ ω, (z ω) ^ α ∂tilt π h) := by
  sorry

theorem inverse_bayes_two_atoms {l t w H₀ H₁ : ℝ} (hH₀ : 0 < H₀) (hH₁ : 0 < H₁)
    (φ : ℝ → ℝ) :
    normalize (((1 - w) / H₀) * H₀ * φ l + (w / H₁) * H₁ * φ t)
      (((1 - w) / H₀) * H₀ * l + (w / H₁) * H₁ * t)
      (((1 - w) / H₀) * H₀ + (w / H₁) * H₁) =
    posterior (mix w l t) (mix w (φ l) (φ t)) := by
  sorry

theorem inverse_prior_weights {w H₀ H₁ : ℝ} (hw : w ∈ Icc (0 : ℝ) 1)
    (hH₀ : 0 < H₀) (hH₁ : 0 < H₁) :
    0 ≤ (1 - w) / H₀ ∧ 0 ≤ w / H₁ ∧ 0 < (1 - w) / H₀ + w / H₁ := by
  sorry

theorem power_change_of_coordinates {r a b : ℝ} (hr : 0 ≤ r) (hb : b ≠ 0) :
    (r ^ b) ^ (a / b) = r ^ a := by
  sorry

theorem likelihood_factor {r a b c n : ℝ} (hr : 0 < r) (hb : b ≠ 0) :
    likelihood (c + a) n r = likelihood c n r * (r ^ b) ^ (a / b) := by
  sorry

theorem likelihood_positive {r c n : ℝ} (hr : 0 < r) : 0 < likelihood c n r := by
  sorry

theorem msc_likelihood_identity {r c n : ℝ} (hr : 0 < r) :
    (r / (r + 2)) ^ c * (1 / (r + 2)) ^ (n - c) = likelihood c n r := by
  sorry

theorem likelihood_le_one {r c n : ℝ} (hr : 1 ≤ r) (hc : 0 ≤ c) (hcn : c ≤ n) :
    likelihood c n r ≤ 1 := by
  sorry

theorem msc_odds_parameter {t : ℝ} :
    (3 * Real.exp t - 2) / ((3 * Real.exp t - 2) + 2) =
      1 - (2 / 3 : ℝ) * Real.exp (-t) := by
  sorry

theorem ordered_posteriors {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    posterior x y 2 ≤ posterior x y 1 ∧ posterior x y 1 ≤ posterior x y 0 := by
  sorry

theorem power_chord_lower {α u x : ℝ} (hα : 1 < α) (hu : 1 < u) (hx : 1 ≤ x) :
    1 + (x - 1) * u ^ (α - 1) ≤ chord (fun z : ℝ => z ^ α) 1 u x := by
  sorry

theorem unbounded_two_atom_exists {α x y : ℝ} (hα : 1 < α) (hx : 1 < x)
    (hy : x ^ α ≤ y) : ∃ u, 1 < u ∧ TwoAtomMoments (fun z : ℝ => z ^ α) 1 u x y := by
  sorry

theorem positive_two_atom_exists {α x y : ℝ} (hα : 1 < α) (hx : 1 < x)
    (hy : x ^ α ≤ y) :
    ∃ l u, 1 < l ∧ l < u ∧ TwoAtomMoments (fun z : ℝ => z ^ α) l u x y := by
  sorry

theorem unbounded_moment_iff {α x y : ℝ} (hα : 1 < α) :
    (∃ u, 1 < u ∧ TwoAtomMoments (fun z : ℝ => z ^ α) 1 u x y) ↔
      (x = 1 ∧ y = 1) ∨ (1 < x ∧ x ^ α ≤ y) := by
  sorry

theorem unbounded_integral_region {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {z : Ω → ℝ} {α : ℝ} (hα : 1 < α)
    (hz : Integrable z μ) (hp : Integrable (fun ω => (z ω) ^ α) μ)
    (hs : ∀ᵐ ω ∂μ, 1 ≤ z ω) :
    ((∫ ω, z ω ∂μ) = 1 ∧ (∫ ω, (z ω) ^ α ∂μ) = 1) ∨
      (1 < (∫ ω, z ω ∂μ) ∧ (∫ ω, z ω ∂μ) ^ α ≤ (∫ ω, (z ω) ^ α ∂μ)) := by
  sorry

theorem posterior_uniform : posterior 1 1 = fun _ => (1 / 3 : ℝ) := by
  sorry

theorem posterior_tied_top (x : ℝ) : posterior x x 0 = posterior x x 1 := by
  sorry

theorem posterior_tied_bottom (y : ℝ) : posterior 1 y 1 = posterior 1 y 2 := by
  sorry

theorem oddsCoordinate_ge_one {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) :
    1 ≤ oddsCoordinate b t := by
  sorry

theorem oddsCoordinate_gt_one {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    1 < oddsCoordinate b t := by
  sorry

theorem branchCoordinate_nonneg {b z : ℝ} (hb : 0 < b) (hz : 1 ≤ z) :
    0 ≤ branchCoordinate b z := by
  sorry

theorem branchCoordinate_pos {b z : ℝ} (hb : 0 < b) (hz : 1 < z) :
    0 < branchCoordinate b z := by
  sorry

theorem branchCoordinate_inverse {b z : ℝ} (hb : 0 < b) (hz : 1 ≤ z) :
    oddsCoordinate b (branchCoordinate b z) = z := by
  sorry

theorem branchCoordinate_interval {b T₀ T₁ z : ℝ} (hb : 0 < b)
    (hT₀ : 0 ≤ T₀) (hT : T₀ ≤ T₁)
    (hz : z ∈ Icc (oddsCoordinate b T₀) (oddsCoordinate b T₁)) :
    branchCoordinate b z ∈ Icc T₀ T₁ := by
  sorry

theorem strict_mean_gt_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {z : Ω → ℝ} (hz : Integrable z μ)
    (hs : ∀ᵐ ω ∂μ, 1 < z ω) : 1 < ∫ ω, z ω ∂μ := by
  sorry

theorem positive_integral_region {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {z : Ω → ℝ} {α : ℝ} (hα : 1 < α)
    (hz : Integrable z μ) (hp : Integrable (fun ω => (z ω) ^ α) μ)
    (hs : ∀ᵐ ω ∂μ, 1 < z ω) :
    1 < (∫ ω, z ω ∂μ) ∧ (∫ ω, z ω ∂μ) ^ α ≤ (∫ ω, (z ω) ^ α ∂μ) := by
  sorry

theorem positive_tied_top_attainment {b x : ℝ} (hb : 0 < b) (hx : 1 < x) :
    ∃ t, 0 < t ∧
      posterior (oddsCoordinate b t) (oddsCoordinate b t) = posterior x x := by
  sorry

theorem positive_tied_bottom_attainment {a y : ℝ} (ha : 0 < a) (hy : 1 < y) :
    ∃ t, 0 < t ∧ posterior 1 (oddsCoordinate a t) = posterior 1 y := by
  sorry

theorem posterior_injective {x y x' y' : ℝ}
    (hD : 1 + x + y ≠ 0) (hD' : 1 + x' + y' ≠ 0)
    (h : posterior x y = posterior x' y') : x = x' ∧ y = y' := by
  sorry

theorem point_prior_iff {α x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) :
    (∃ z, 1 ≤ z ∧ posterior x y = posterior z (z ^ α)) ↔ y = x ^ α := by
  sorry

end PriorRegionChallenge
