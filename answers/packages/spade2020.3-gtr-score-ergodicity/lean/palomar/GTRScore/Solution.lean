import GTRScore.Main

noncomputable section
open scoped BigOperators RealInnerProductSpace
open MeasureTheory

namespace GTRScoreChallenge

-- BEGIN SHARED DEFINITIONS
def resetMass (lambda pi t u0 : ℝ) : ℝ :=
  pi * (1 - Real.exp (-lambda * t)) + Real.exp (-lambda * t) * u0

def resetSlope {ι : Type*} (s : Finset ι) (lambda t u0 : ℝ)
    (q u : ι → ℝ) : ℝ :=
  Real.exp (-lambda * t) * ∑ k ∈ s, q k * (u k - u0)

def productSlope {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (p d : ι → ℝ) : ℝ :=
  ∑ i ∈ s, d i * ∏ j ∈ s.erase i, p j

def mixtureMass {ι : Type*} (s : Finset ι) (c p : ι → ℝ) : ℝ :=
  ∑ i ∈ s, c i * p i

def mixtureSlope {ι : Type*} (s : Finset ι) (c d : ι → ℝ) : ℝ :=
  ∑ i ∈ s, c i * d i

def radialScore {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w g : E) : ℝ := ⟪w, g⟫_ℝ / ‖w‖

def contourScore {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w g : E) : ℝ := ⟪w, g⟫_ℝ / (‖w‖ * ‖g‖)
-- END SHARED DEFINITIONS

theorem damped_linear (x : ℝ) :
    x * Real.exp (-x) ≤ 1 - Real.exp (-x) := by
  exact GTRScore.damped_linear x

theorem generator_row_bound {ι : Type*} (s : Finset ι)
    (q u : ι → ℝ) (u0 kappa : ℝ)
    (hq : ∀ k ∈ s, 0 ≤ q k)
    (hu : ∀ k ∈ s, 0 ≤ u k ∧ u k ≤ 1)
    (hu0 : 0 ≤ u0 ∧ u0 ≤ 1)
    (hkappa : (∑ k ∈ s, q k) ≤ kappa) :
    |∑ k ∈ s, q k * (u k - u0)| ≤ kappa := by
  exact GTRScore.generator_row_bound s q u u0 kappa hq hu hu0 hkappa

theorem reset_mass_lower (lambda pi t u0 : ℝ) (hu0 : 0 ≤ u0) :
    pi * (1 - Real.exp (-lambda * t)) ≤ resetMass lambda pi t u0 := by
  exact GTRScore.reset_mass_lower lambda pi t u0 hu0

theorem reset_slope_bound {ι : Type*} (s : Finset ι)
    (q u : ι → ℝ) (lambda t u0 kappa : ℝ)
    (hq : ∀ k ∈ s, 0 ≤ q k)
    (hu : ∀ k ∈ s, 0 ≤ u k ∧ u k ≤ 1)
    (hu0 : 0 ≤ u0 ∧ u0 ≤ 1)
    (hkappa : (∑ k ∈ s, q k) ≤ kappa) :
    |resetSlope s lambda t u0 q u| ≤ kappa * Real.exp (-lambda * t) := by
  exact GTRScore.reset_slope_bound s q u lambda t u0 kappa hq hu hu0 hkappa

theorem reset_log_time_bound {ι : Type*} (s : Finset ι)
    (q u : ι → ℝ) (lambda pi t u0 kappa : ℝ)
    (hlambda : 0 < lambda) (hpi : 0 < pi) (ht : 0 ≤ t)
    (hk0 : 0 ≤ kappa)
    (hq : ∀ k ∈ s, 0 ≤ q k)
    (hu : ∀ k ∈ s, 0 ≤ u k ∧ u k ≤ 1)
    (hu0 : 0 ≤ u0 ∧ u0 ≤ 1)
    (hkappa : (∑ k ∈ s, q k) ≤ kappa) :
    |t * resetSlope s lambda t u0 q u| ≤
      (kappa / (lambda * pi)) * resetMass lambda pi t u0 := by
  exact GTRScore.reset_log_time_bound s q u lambda pi t u0 kappa hlambda hpi ht hk0 hq hu hu0 hkappa

theorem rate_scaled_bound (p dp B r t : ℝ)
    (h : |(r * t) * dp| ≤ B * p) :
    |t * (r * dp)| ≤ B * p := by
  exact GTRScore.rate_scaled_bound p dp B r t h

theorem product_derivative {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ → ℝ) (d : ι → ℝ) (x : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (d i) x) :
    HasDerivAt (fun y => ∏ i ∈ s, f i y)
      (productSlope s (fun i => f i x) d) x := by
  exact GTRScore.product_derivative s f d x hf

theorem product_score_bound {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (p d B : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (hB : ∀ i ∈ s, 0 ≤ B i)
    (hd : ∀ i ∈ s, |d i| ≤ B i * p i) :
    |productSlope s p d| ≤ (∑ i ∈ s, B i) * ∏ i ∈ s, p i := by
  exact GTRScore.product_score_bound s p d B hp hB hd

theorem product_constant_bound {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (p d : ι → ℝ) (B : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hB : 0 ≤ B)
    (hd : ∀ i ∈ s, |d i| ≤ B * p i) :
    |productSlope s p d| ≤ ((s.card : ℝ) * B) * ∏ i ∈ s, p i := by
  exact GTRScore.product_constant_bound s p d B hp hB hd

theorem mixture_score_bound {ι : Type*} (s : Finset ι)
    (c p d : ι → ℝ) (B : ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (hd : ∀ i ∈ s, |d i| ≤ B * p i) :
    |mixtureSlope s c d| ≤ B * mixtureMass s c p := by
  exact GTRScore.mixture_score_bound s c p d B hc hd

theorem integral_score_bound {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) (p d : Ω → ℝ) (B : ℝ)
    (hp : Integrable p mu) (hd : Integrable d mu)
    (hbound : ∀ᵐ z ∂mu, |d z| ≤ B * p z) :
    |∫ z, d z ∂mu| ≤ B * ∫ z, p z ∂mu := by
  exact GTRScore.integral_score_bound mu p d B hp hd hbound

theorem normalized_score_bound (p d B : ℝ) (hp : 0 < p)
    (h : |d| ≤ B * p) : |d / p| ≤ B := by
  exact GTRScore.normalized_score_bound p d B hp h

theorem gaussian_radial_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w v h g : E) (a C : ℝ)
    (hscore : g = -v + h)
    (hcoercive : a * ‖w‖ ^ 2 ≤ ⟪w, v⟫_ℝ)
    (herror : ‖h‖ ≤ C) :
    ⟪w, g⟫_ℝ ≤ -a * ‖w‖ ^ 2 + C * ‖w‖ := by
  exact GTRScore.gaussian_radial_bound w v h g a C hscore hcoercive herror

theorem gaussian_norm_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w v h g : E) (b C : ℝ)
    (hscore : g = -v + h)
    (hop : ‖v‖ ≤ b * ‖w‖) (herror : ‖h‖ ≤ C) :
    ‖g‖ ≤ b * ‖w‖ + C := by
  exact GTRScore.gaussian_norm_bound w v h g b C hscore hop herror

theorem scalar_contour_bound (a b C r n d : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hr : 0 < r) (hn : 0 < n)
    (hcut : 2 * C ≤ a * r)
    (hd : d ≤ -a * r ^ 2 + C * r)
    (hnorm : n ≤ b * r + C) :
    d / (r * n) ≤ -a / (2 * b + a) := by
  exact GTRScore.scalar_contour_bound a b C r n d ha hb hr hn hcut hd hnorm

theorem gaussian_thresholds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w v h g : E) (a b C M : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hscore : g = -v + h)
    (hcoercive : a * ‖w‖ ^ 2 ≤ ⟪w, v⟫_ℝ)
    (hop : ‖v‖ ≤ b * ‖w‖) (herror : ‖h‖ ≤ C)
    (hcut : max 1 (max (2 * C / a) (2 * M / a)) ≤ ‖w‖) :
    g ≠ 0 ∧ radialScore w g ≤ -M ∧
      contourScore w g ≤ -a / (2 * b + a) ∧ -a / (2 * b + a) < 0 := by
  exact GTRScore.gaussian_thresholds w v h g a b C M ha hb hC hM hscore hcoercive hop herror hcut

theorem posterior_tail_certificate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v h g : E → E) (a b C : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hscore : ∀ w, g w = -v w + h w)
    (hcoercive : ∀ w, a * ‖w‖ ^ 2 ≤ ⟪w, v w⟫_ℝ)
    (hop : ∀ w, ‖v w‖ ≤ b * ‖w‖)
    (herror : ∀ w, ‖h w‖ ≤ C) :
    (∀ M : ℝ, 0 < M → ∃ R : ℝ, 0 < R ∧
      ∀ w, R ≤ ‖w‖ → radialScore w (g w) ≤ -M) ∧
    (∃ R : ℝ, 0 < R ∧ ∀ w, R ≤ ‖w‖ →
      contourScore w (g w) ≤ -a / (2 * b + a)) := by
  exact GTRScore.posterior_tail_certificate v h g a b C ha hb hC hscore hcoercive hop herror

end GTRScoreChallenge
