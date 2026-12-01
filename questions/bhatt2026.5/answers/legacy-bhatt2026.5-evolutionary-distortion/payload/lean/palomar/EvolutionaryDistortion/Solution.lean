import EvolutionaryDistortion.Gamma

noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace EvolutionaryDistortionChallenge

open EvolutionaryDistortion

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem exponential_identity (u v : I → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    hilbert (fun i => Real.exp (-c*u i)) (fun i => Real.exp (-c*v i)) = c*tropical u v := by
  exact EvolutionaryDistortion.exponential_identity u v c hc

theorem straddling_calibration (g : ℝ → ℝ) (L H a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : SecantBounds g L H a b)
    (u v : I → ℝ) (hu : InInterval L H u) (hv : InInterval L H v)
    (hcross : Straddles u v) :
    a*tropical u v ≤ tropical (g ∘ u) (g ∘ v) ∧
      tropical (g ∘ u) (g ∘ v) ≤ b*tropical u v := by
  exact EvolutionaryDistortion.straddling_calibration g L H a b ha hb hs u v hu hv hcross

theorem common_diameter_calibration (g : ℝ → ℝ) (L H a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : SecantBounds g L H a b)
    (u v : I → ℝ) (hu : InInterval L H u) (hv : InInterval L H v)
    (hdiam : finiteMax u = finiteMax v) :
    a*tropical u v ≤ tropical (g ∘ u) (g ∘ v) ∧
      tropical (g ∘ u) (g ∘ v) ≤ b*tropical u v := by
  exact EvolutionaryDistortion.common_diameter_calibration g L H a b ha hb hs u v hu hv hdiam

theorem calibration_iff_secants (g : ℝ → ℝ) (L H a b : ℝ)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : MonotoneOn g (Icc L H)) :
    Calibration3 g L H a b ↔ SecantBounds g L H a b := by
  exact EvolutionaryDistortion.calibration_iff_secants g L H a b hL ha hb hg

theorem secants_iff_derivatives (g g' : ℝ → ℝ) (L H a b : ℝ)
    (hLH : L < H) (hg : ∀ x ∈ Icc L H, HasDerivAt g (g' x) x) :
    SecantBounds g L H a b ↔ ∀ x ∈ Icc L H, a ≤ g' x ∧ g' x ≤ b := by
  exact EvolutionaryDistortion.secants_iff_derivatives g g' L H a b hLH hg

theorem shift_rigidity (g : ℝ → ℝ) (hzero : g 0 = 0)
    (hmono : MonotoneOn g (Ici 0)) :
    ShiftCompatible g ↔ ∃ c, 0 ≤ c ∧ ∀ t, 0 ≤ t → g t = c*t := by
  exact EvolutionaryDistortion.shift_rigidity g hzero hmono

theorem kernel_rigidity (f : ℝ → ℝ) (hzero : f 0 = 1)
    (hpos : ∀ t, 0 ≤ t → 0 < f t) (hanti : AntitoneOn f (Ici 0)) :
    ShiftCompatible (logKernel f) ↔
      ∃ c, 0 ≤ c ∧ ∀ t, 0 ≤ t → f t = Real.exp (-c*t) := by
  exact EvolutionaryDistortion.kernel_rigidity f hzero hpos hanti

theorem profile_derivative (M : RateMixture J) (t : ℝ) :
    HasDerivAt M.profile (M.effective t) t := by
  exact EvolutionaryDistortion.profile_derivative M t

theorem variance_formula (M : RateMixture J) (t : ℝ) :
    M.variance t = M.moment 2 t/M.mass t - (M.effective t)^2 := by
  exact EvolutionaryDistortion.variance_formula M t

theorem effective_derivative (M : RateMixture J) (t : ℝ) :
    HasDerivAt M.effective (-M.variance t) t := by
  exact EvolutionaryDistortion.effective_derivative M t

theorem effective_antitone (M : RateMixture J) : Antitone M.effective := by
  exact EvolutionaryDistortion.effective_antitone M

theorem effective_at_zero (M : RateMixture J) : M.effective 0 = ∑ j, M.weight j*M.rate j := by
  exact EvolutionaryDistortion.effective_at_zero M

theorem mixture_calibration_iff (M : RateMixture J) (L H a b : ℝ)
    (hL : 0 ≤ L) (hLH : L < H) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Calibration3 M.profile L H a b ↔ a ≤ M.effective H ∧ M.effective L ≤ b := by
  exact EvolutionaryDistortion.mixture_calibration_iff M L H a b hL hLH ha hb

theorem mixture_distance_bounds {I : Type*} [Fintype I] [Nonempty I]
    (M : RateMixture J) (L H : ℝ) (hLH : L < H)
    (u v : I → ℝ) (hu : InInterval L H u) (hv : InInterval L H v)
    (hdiam : finiteMax u = finiteMax v) :
    M.effective H*tropical u v ≤ hilbert (M.mass ∘ u) (M.mass ∘ v) ∧
      hilbert (M.mass ∘ u) (M.mass ∘ v) ≤ M.effective L*tropical u v := by
  exact EvolutionaryDistortion.mixture_distance_bounds M L H hLH u v hu hv hdiam

theorem effective_limit (M : RateMixture J) (k : J) (hk : ∀ j, M.rate k ≤ M.rate j) :
    Tendsto M.effective atTop (𝓝 (M.rate k)) := by
  exact EvolutionaryDistortion.effective_limit M k hk

theorem uniform_lower_iff (M : RateMixture J) (k : J) (hk : ∀ j, M.rate k ≤ M.rate j)
    (a : ℝ) (ha : 0 ≤ a) :
    (∀ H, 0 < H → Calibration3 M.profile 0 H a (M.effective 0)) ↔ a ≤ M.rate k := by
  exact EvolutionaryDistortion.uniform_lower_iff M k hk a ha

theorem effective_strictAnti (M : RateMixture J) (hmix : ∃ i j, M.rate i ≠ M.rate j) :
    StrictAnti M.effective := by
  exact EvolutionaryDistortion.effective_strictAnti M hmix

theorem mixture_shift_iff_constant (M : RateMixture J) :
    ShiftCompatible M.profile ↔ ∃ c, ∀ j, M.rate j=c := by
  exact EvolutionaryDistortion.mixture_shift_iff_constant M

theorem mixed_rate_shift_obstruction (M : RateMixture J)
    (hmix : ∃ i j, M.rate i ≠ M.rate j) (s t c : ℝ)
    (hs : 0 < s) (hst : s < t) (hc : 0 < c) :
    Ultra3 (cherry s t) ∧ Ultra3 (cherry (s+c) (t+c)) ∧
    (∀ i, 0 < cherry s t i ∧ 0 < cherry (s+c) (t+c) i) ∧
    tropical (cherry (s+c) (t+c)) (cherry s t)=0 ∧
    0 < hilbert (M.mass ∘ cherry (s+c) (t+c)) (M.mass ∘ cherry s t) := by
  exact EvolutionaryDistortion.mixed_rate_shift_obstruction M hmix s t c hs hst hc

theorem collapse_distance_exact :
    tropical (cherry (Real.log 2) (Real.log 4))
      (cherry (Real.log (20/7)) (Real.log 8))=Real.log (7/5) := by
  exact EvolutionaryDistortion.collapse_distance_exact 

theorem uncalibrated_collapse :
    let u := cherry (Real.log 2) (Real.log 4)
    let v := cherry (Real.log (20/7)) (Real.log 8)
    Ultra3 u ∧ Ultra3 v ∧ (∀ i, 0 < u i ∧ 0 < v i) ∧
      0 < tropical u v ∧ hilbert (invariantKernel ∘ u) (invariantKernel ∘ v)=0 := by
  exact EvolutionaryDistortion.uncalibrated_collapse 

theorem relative_noise_bound (p q p' q' : I → ℝ) (δ : ℝ) (hδ : δ<1)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hep : RelativeError δ p p') (heq : RelativeError δ q q') :
    |hilbert p' q'-hilbert p q| ≤ 2*noiseWidth δ := by
  exact EvolutionaryDistortion.relative_noise_bound p q p' q' δ hδ hp hq hep heq

theorem calibrated_noise_interval {J : Type*} [Fintype J] [Nonempty J]
    (M : RateMixture J) (L H δ : ℝ) (hLH : L<H) (hδ : δ<1)
    (hpositive : 0 < M.effective H)
    (u v p' q' : I → ℝ) (hu : InInterval L H u) (hv : InInterval L H v)
    (hdiam : finiteMax u=finiteMax v)
    (hep : RelativeError δ (M.mass ∘ u) p') (heq : RelativeError δ (M.mass ∘ v) q') :
    max 0 ((hilbert p' q'-2*noiseWidth δ)/M.effective L) ≤ tropical u v ∧
      tropical u v ≤ (hilbert p' q'+2*noiseWidth δ)/M.effective H := by
  exact EvolutionaryDistortion.calibrated_noise_interval M L H δ hLH hδ hpositive u v p' q' hu hv hdiam hep heq

theorem noise_bound_sharp (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ<1) :
    RelativeError δ (cherry 1 1) (cherry (1+δ) (1-δ)) ∧
    RelativeError δ (cherry 1 1) (cherry (1-δ) (1+δ)) ∧
    hilbert (cherry (1+δ) (1-δ)) (cherry (1-δ) (1+δ))=2*noiseWidth δ := by
  exact EvolutionaryDistortion.noise_bound_sharp δ hδ0 hδ1

theorem gamma_calibration_iff (α L H a b : ℝ) (hα : 0<α) (hL : 0≤L)
    (hLH : L<H) (ha : 0≤a) (hb : 0≤b) :
    Calibration3 (gammaProfile α) L H a b ↔ a≤α/(α+H) ∧ α/(α+L)≤b := by
  exact EvolutionaryDistortion.gamma_calibration_iff α L H a b hα hL hLH ha hb

theorem gamma_positive_saturation (α ε : ℝ) (hα : 0<α) (hε : 0<ε) :
    ∃ u v : Fin 3 → ℝ, Ultra3 u ∧ Ultra3 v ∧
      (∀ i, 0<u i ∧ 0<v i) ∧ finiteMax u=finiteMax v ∧ tropical u v=1 ∧
      hilbert (gammaKernel α ∘ u) (gammaKernel α ∘ v)<ε := by
  exact EvolutionaryDistortion.gamma_positive_saturation α ε hα hε

end EvolutionaryDistortionChallenge
