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
    (w g : E) : ℝ := ⟪w, g⟫ / ‖w‖

def contourScore {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w g : E) : ℝ := ⟪w, g⟫ / (‖w‖ * ‖g‖)

def moveFactor (u : ℝ) : ℝ :=
  Real.exp (-|u| / 2) + 1 - min 1 (Real.exp u)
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

theorem column_log_time_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ι → ℝ → ℝ) (π : ι → ℝ) (p : ι → ℝ → ℝ)
    (lambda c κ T : ℝ) (i : ι)
    (hlambda : 0 < lambda) (hc : 0 < c) (hκ : 0 ≤ κ) (hT : 0 ≤ T)
    (hsum : ∑ k, π k = 1)
    (hq : ∀ j k, k ≠ j → ∀ t ∈ Set.Icc 0 T, lambda * π k ≤ q j k t)
    (hpos : ∀ k, k ≠ i → 0 ≤ q i k T)
    (hexit : ∑ k ∈ Finset.univ.erase i, q i k T ≤ κ)
    (hstart : ∀ j, p j 0 ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ t ∈ Set.Icc 0 T, ∑ k, π k * p k t = c)
    (hder : ∀ j t, t ∈ Set.Icc 0 T → HasDerivAt (p j)
      (∑ k ∈ Finset.univ.erase j, q j k t * (p k t - p j t)) t) :
    |T * deriv (p i) T| ≤ (κ / (lambda * c)) * p i T := by
  exact GTRScore.column_log_time_bound q π p lambda c κ T i hlambda hc hκ hT hsum hq hpos hexit hstart hmean hder

theorem gtr_log_time_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ι → ℝ → ℝ) (π : ι → ℝ) (p : ι → ℝ → ℝ)
    (lambda κ T : ℝ) (i a : ι)
    (hlambda : 0 < lambda) (hκ : 0 ≤ κ) (hT : 0 ≤ T)
    (hπ : ∀ j, 0 < π j) (hsum : ∑ k, π k = 1)
    (hq : ∀ j k, k ≠ j → ∀ t ∈ Set.Icc 0 T, lambda * π k ≤ q j k t)
    (hbal : ∀ j k, ∀ t ∈ Set.Icc 0 T, π j * q j k t = π k * q k j t)
    (hexit : ∑ k ∈ Finset.univ.erase i, q i k T ≤ κ)
    (hstart : ∀ j, p j 0 = if j = a then 1 else 0)
    (hder : ∀ j t, t ∈ Set.Icc 0 T → HasDerivAt (p j)
      (∑ k ∈ Finset.univ.erase j, q j k t * (p k t - p j t)) t) :
    |T * deriv (p i) T| ≤ (κ / (lambda * π a)) * p i T := by
  exact GTRScore.gtr_log_time_bound q π p lambda κ T i a hlambda hκ hT hπ hsum hq hbal hexit hstart hder

theorem one_row_compare {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ι → ℝ) (P R : ι → ι → ℝ → ℝ) (π : ι → ℝ) (m : ι) (T : ℝ)
    (hT : 0 ≤ T) (hq : ∀ j k, k ≠ j → 0 ≤ q j k) (hm : 1/4 ≤ π m)
    (hi : ∀ i j, P i j 0 ≤ 7 * R i j 0)
    (hP : ∀ i j t, t ∈ Set.Icc 0 T → HasDerivAt (P i j)
      (∑ k ∈ Finset.univ.erase i, q i k * (P k j t - P i j t)) t)
    (hR : ∀ i j, ∃ r : ι → ℝ, (i ≠ m → r = q i) ∧
      ∀ t ∈ Set.Icc 0 T, HasDerivAt (R i j)
        (∑ k ∈ Finset.univ.erase i, r k * (R k j t - R i j t)) t)
    (hdiag : ∀ t ∈ Set.Icc 0 T, P m m t ≤ 1 ∧ 1/7 ≤ R m m t)
    (hbal : ∀ j, j ≠ m → ∀ t ∈ Set.Icc 0 T,
      π j * P j m t = π m * P m j t ∧
      π j * R j m t = (π m - 1/8) * R m j t ∧ 0 ≤ π j ∧ 0 ≤ R m j t)
    (i j : ι) : P i j T ≤ 7 * R i j T := by
  exact GTRScore.one_row_compare q P R π m T hT hq hm hi hP hR hdiag hbal i j

theorem shorten_four (P : Fin 4 → Fin 4 → ℝ → ℝ)
    (hp : ∀ i j t, 0 ≤ t → 0 ≤ P i j t)
    (hs : ∀ i j t u, 0 ≤ t → 0 ≤ u →
      P i j (t + u) = ∑ k, P i k t * P k j u)
    (hd : ∀ i s t, 0 ≤ s → s ≤ t → P i i t ≤ P i i s)
    (i j : Fin 4) (d s : ℝ) (hd0 : 0 ≤ d) (hl : 3 * d ≤ s) (hh : s ≤ 4 * d) :
    P i j (4 * d) ≤ 64 * P i j s := by
  exact GTRScore.shorten_four P hp hs hd i j d s hd0 hl hh

theorem profile_comparison {Θ X F : Type*} [Nonempty Θ] (A : Finset X) (S : Finset F)
    (p q : Θ → X → F → ℝ) (shift : Θ → Θ)
    (hp : ∀ b x f, x ∈ A → f ∈ S → 0 ≤ p b x f)
    (hfactor : ∀ b x f, x ∈ A → f ∈ S → p b x f ≤ 448 * q (shift b) x f)
    (hbound : BddAbove (Set.range (fun b => ∑ x ∈ A, ∏ f ∈ S, q b x f))) :
    (⨆ b, ∑ x ∈ A, ∏ f ∈ S, p b x f) ≤
      448 ^ S.card * (⨆ b, ∑ x ∈ A, ∏ f ∈ S, q b x f) := by
  exact GTRScore.profile_comparison A S p q shift hp hfactor hbound

theorem profile_drift {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : ℕ → ℝ) (u v : ℕ → Ω → ℝ)
    (hr : Filter.Tendsto r Filter.atTop Filter.atTop)
    (hu : ∀ n, Measurable (u n)) (hv : ∀ n, Measurable (v n))
    (hdir : ∀ᵐ z ∂μ, ∃ a : ℝ, a ≠ 0 ∧
      Filter.Tendsto (fun n => u n z / r n) Filter.atTop (nhds a) ∧
      Filter.Tendsto (fun n => v n z / r n) Filter.atTop (nhds (-a))) :
    Filter.Tendsto (fun n =>
      ∫ z, (moveFactor (u n z) + moveFactor (v n z)) / 2 ∂μ)
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  exact GTRScore.profile_drift μ r u v hr hu hv hdir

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
    (hcoercive : a * ‖w‖ ^ 2 ≤ ⟪w, v⟫)
    (herror : ‖h‖ ≤ C) :
    ⟪w, g⟫ ≤ -a * ‖w‖ ^ 2 + C * ‖w‖ := by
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
    (hcoercive : a * ‖w‖ ^ 2 ≤ ⟪w, v⟫)
    (hop : ‖v‖ ≤ b * ‖w‖) (herror : ‖h‖ ≤ C)
    (hcut : max 1 (max (2 * C / a) (2 * M / a)) ≤ ‖w‖) :
    g ≠ 0 ∧ radialScore w g ≤ -M ∧
      contourScore w g ≤ -a / (2 * b + a) ∧ -a / (2 * b + a) < 0 := by
  exact GTRScore.gaussian_thresholds w v h g a b C M ha hb hC hM hscore hcoercive hop herror hcut

theorem posterior_tail_certificate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v h g : E → E) (a b C : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hscore : ∀ w, g w = -v w + h w)
    (hcoercive : ∀ w, a * ‖w‖ ^ 2 ≤ ⟪w, v w⟫)
    (hop : ∀ w, ‖v w‖ ≤ b * ‖w‖)
    (herror : ∀ w, ‖h w‖ ≤ C) :
    (∀ M : ℝ, 0 < M → ∃ R : ℝ, 0 < R ∧
      ∀ w, R ≤ ‖w‖ → radialScore w (g w) ≤ -M) ∧
    (∃ R : ℝ, 0 < R ∧ ∀ w, R ≤ ‖w‖ →
      contourScore w (g w) ≤ -a / (2 * b + a)) := by
  exact GTRScore.posterior_tail_certificate v h g a b C ha hb hC hscore hcoercive hop herror

end GTRScoreChallenge
