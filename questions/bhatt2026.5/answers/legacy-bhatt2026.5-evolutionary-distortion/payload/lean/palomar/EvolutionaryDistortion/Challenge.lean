import Mathlib

-- BEGIN SHARED DEFINITIONS
noncomputable section
open scoped BigOperators
namespace EvolutionaryDistortion

def finiteMax {I : Type*} [Fintype I] [Nonempty I] (x : I → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x

/-- Maximum minus minimum, with the minimum written as minus a maximum. -/
def spread {I : Type*} [Fintype I] [Nonempty I] (x : I → ℝ) : ℝ :=
  finiteMax x + finiteMax (fun i => -x i)

def tropical {I : Type*} [Fintype I] [Nonempty I] (u v : I → ℝ) : ℝ :=
  spread (fun i => u i - v i)

/-- Hilbert distance of strictly positive profiles; positivity is required in theorems. -/
def hilbert {I : Type*} [Fintype I] [Nonempty I] (p q : I → ℝ) : ℝ :=
  tropical (fun i => Real.log (p i)) (fun i => Real.log (q i))

def logKernel (f : ℝ → ℝ) (t : ℝ) : ℝ := -Real.log (f t)

def InInterval {I : Type*} (L H : ℝ) (u : I → ℝ) : Prop :=
  ∀ i, L ≤ u i ∧ u i ≤ H

def Straddles {I : Type*} (u v : I → ℝ) : Prop :=
  (∃ i, u i ≤ v i) ∧ (∃ i, v i ≤ u i)

/-- Bounds on every scalar secant, without division at coincident endpoints. -/
def SecantBounds (g : ℝ → ℝ) (L H a b : ℝ) : Prop :=
  ∀ s t, L ≤ s → s ≤ t → t ≤ H →
    a * (t-s) ≤ g t - g s ∧ g t - g s ≤ b * (t-s)

/-- Coordinates are the leaf pairs 01, 02, 12. -/
def Ultra3 (u : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ u 0 ≤ max (u 1) (u 2) ∧
    u 1 ≤ max (u 0) (u 2) ∧ u 2 ≤ max (u 0) (u 1)

def cherry (s H : ℝ) (i : Fin 3) : ℝ := if i = 0 then s else H

/-- Calibration on actual three-leaf ultrametrics with the same prescribed diameter. -/
def Calibration3 (g : ℝ → ℝ) (L H a b : ℝ) : Prop :=
  ∀ u v : Fin 3 → ℝ, Ultra3 u → Ultra3 v →
    InInterval L H u → InInterval L H v →
    finiteMax u = H → finiteMax v = H →
    a * tropical u v ≤ tropical (g ∘ u) (g ∘ v) ∧
      tropical (g ∘ u) (g ∘ v) ≤ b * tropical u v

/-- Even zero-distance shifts of three-leaf trees must remain indistinguishable. -/
def ShiftCompatible (g : ℝ → ℝ) : Prop :=
  ∀ s t c, 0 ≤ s → s ≤ t → 0 ≤ c →
    tropical (g ∘ cherry (s+c) (t+c)) (g ∘ cherry s t) = 0

def oddExtension (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then g x else -g (-x)

/-- The rate categories have strictly positive weights; zero-weight categories are removed. -/
structure RateMixture (J : Type*) [Fintype J] where
  weight : J → ℝ
  rate : J → ℝ
  weight_pos : ∀ j, 0 < weight j
  total_weight : ∑ j, weight j = 1
  rate_nonneg : ∀ j, 0 ≤ rate j

def RateMixture.mass {J : Type*} [Fintype J] (M : RateMixture J) (t : ℝ) : ℝ :=
  ∑ j, M.weight j * Real.exp (-M.rate j * t)

def RateMixture.moment {J : Type*} [Fintype J] (M : RateMixture J) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j, M.weight j * Real.exp (-M.rate j * t) * M.rate j ^ k

def RateMixture.effective {J : Type*} [Fintype J] (M : RateMixture J) (t : ℝ) : ℝ :=
  M.moment 1 t / M.mass t

def RateMixture.profile {J : Type*} [Fintype J] (M : RateMixture J) : ℝ → ℝ :=
  logKernel M.mass

def RateMixture.variance {J : Type*} [Fintype J] (M : RateMixture J) (t : ℝ) : ℝ :=
  (∑ j, M.weight j * Real.exp (-M.rate j * t) * (M.rate j-M.effective t)^2) / M.mass t

def RelativeError {I : Type*} (δ : ℝ) (p p' : I → ℝ) : Prop :=
  ∀ i, (1-δ) * p i ≤ p' i ∧ p' i ≤ (1+δ) * p i

def noiseWidth (δ : ℝ) : ℝ := Real.log (1+δ) - Real.log (1-δ)

def invariantKernel (t : ℝ) : ℝ := (1+Real.exp (-t))/2

def gammaProfile (α t : ℝ) : ℝ := α*Real.log (1+t/α)

def gammaKernel (α t : ℝ) : ℝ := Real.exp (-gammaProfile α t)

end EvolutionaryDistortion
-- END SHARED DEFINITIONS

noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace EvolutionaryDistortionChallenge

open EvolutionaryDistortion

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem exponential_identity (u v : I → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    hilbert (fun i => Real.exp (-c*u i)) (fun i => Real.exp (-c*v i)) = c*tropical u v := by
  sorry

theorem straddling_calibration (g : ℝ → ℝ) (L H a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : SecantBounds g L H a b)
    (u v : I → ℝ) (hu : InInterval L H u) (hv : InInterval L H v)
    (hcross : Straddles u v) :
    a*tropical u v ≤ tropical (g ∘ u) (g ∘ v) ∧
      tropical (g ∘ u) (g ∘ v) ≤ b*tropical u v := by
  sorry

theorem common_diameter_calibration (g : ℝ → ℝ) (L H a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : SecantBounds g L H a b)
    (u v : I → ℝ) (hu : InInterval L H u) (hv : InInterval L H v)
    (hdiam : finiteMax u = finiteMax v) :
    a*tropical u v ≤ tropical (g ∘ u) (g ∘ v) ∧
      tropical (g ∘ u) (g ∘ v) ≤ b*tropical u v := by
  sorry

theorem calibration_iff_secants (g : ℝ → ℝ) (L H a b : ℝ)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : MonotoneOn g (Icc L H)) :
    Calibration3 g L H a b ↔ SecantBounds g L H a b := by
  sorry

theorem secants_iff_derivatives (g g' : ℝ → ℝ) (L H a b : ℝ)
    (hLH : L < H) (hg : ∀ x ∈ Icc L H, HasDerivAt g (g' x) x) :
    SecantBounds g L H a b ↔ ∀ x ∈ Icc L H, a ≤ g' x ∧ g' x ≤ b := by
  sorry

theorem shift_rigidity (g : ℝ → ℝ) (hzero : g 0 = 0)
    (hmono : MonotoneOn g (Ici 0)) :
    ShiftCompatible g ↔ ∃ c, 0 ≤ c ∧ ∀ t, 0 ≤ t → g t = c*t := by
  sorry

theorem kernel_rigidity (f : ℝ → ℝ) (hzero : f 0 = 1)
    (hpos : ∀ t, 0 ≤ t → 0 < f t) (hanti : AntitoneOn f (Ici 0)) :
    ShiftCompatible (logKernel f) ↔
      ∃ c, 0 ≤ c ∧ ∀ t, 0 ≤ t → f t = Real.exp (-c*t) := by
  sorry

theorem profile_derivative (M : RateMixture J) (t : ℝ) :
    HasDerivAt M.profile (M.effective t) t := by
  sorry

theorem variance_formula (M : RateMixture J) (t : ℝ) :
    M.variance t = M.moment 2 t/M.mass t - (M.effective t)^2 := by
  sorry

theorem effective_derivative (M : RateMixture J) (t : ℝ) :
    HasDerivAt M.effective (-M.variance t) t := by
  sorry

theorem effective_antitone (M : RateMixture J) : Antitone M.effective := by
  sorry

theorem effective_at_zero (M : RateMixture J) : M.effective 0 = ∑ j, M.weight j*M.rate j := by
  sorry

theorem mixture_calibration_iff (M : RateMixture J) (L H a b : ℝ)
    (hL : 0 ≤ L) (hLH : L < H) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Calibration3 M.profile L H a b ↔ a ≤ M.effective H ∧ M.effective L ≤ b := by
  sorry

theorem mixture_distance_bounds {I : Type*} [Fintype I] [Nonempty I]
    (M : RateMixture J) (L H : ℝ) (hLH : L < H)
    (u v : I → ℝ) (hu : InInterval L H u) (hv : InInterval L H v)
    (hdiam : finiteMax u = finiteMax v) :
    M.effective H*tropical u v ≤ hilbert (M.mass ∘ u) (M.mass ∘ v) ∧
      hilbert (M.mass ∘ u) (M.mass ∘ v) ≤ M.effective L*tropical u v := by
  sorry

theorem effective_limit (M : RateMixture J) (k : J) (hk : ∀ j, M.rate k ≤ M.rate j) :
    Tendsto M.effective atTop (𝓝 (M.rate k)) := by
  sorry

theorem uniform_lower_iff (M : RateMixture J) (k : J) (hk : ∀ j, M.rate k ≤ M.rate j)
    (a : ℝ) (ha : 0 ≤ a) :
    (∀ H, 0 < H → Calibration3 M.profile 0 H a (M.effective 0)) ↔ a ≤ M.rate k := by
  sorry

theorem effective_strictAnti (M : RateMixture J) (hmix : ∃ i j, M.rate i ≠ M.rate j) :
    StrictAnti M.effective := by
  sorry

theorem mixture_shift_iff_constant (M : RateMixture J) :
    ShiftCompatible M.profile ↔ ∃ c, ∀ j, M.rate j=c := by
  sorry

theorem mixed_rate_shift_obstruction (M : RateMixture J)
    (hmix : ∃ i j, M.rate i ≠ M.rate j) (s t c : ℝ)
    (hs : 0 < s) (hst : s < t) (hc : 0 < c) :
    Ultra3 (cherry s t) ∧ Ultra3 (cherry (s+c) (t+c)) ∧
    (∀ i, 0 < cherry s t i ∧ 0 < cherry (s+c) (t+c) i) ∧
    tropical (cherry (s+c) (t+c)) (cherry s t)=0 ∧
    0 < hilbert (M.mass ∘ cherry (s+c) (t+c)) (M.mass ∘ cherry s t) := by
  sorry

theorem collapse_distance_exact :
    tropical (cherry (Real.log 2) (Real.log 4))
      (cherry (Real.log (20/7)) (Real.log 8))=Real.log (7/5) := by
  sorry

theorem uncalibrated_collapse :
    let u := cherry (Real.log 2) (Real.log 4)
    let v := cherry (Real.log (20/7)) (Real.log 8)
    Ultra3 u ∧ Ultra3 v ∧ (∀ i, 0 < u i ∧ 0 < v i) ∧
      0 < tropical u v ∧ hilbert (invariantKernel ∘ u) (invariantKernel ∘ v)=0 := by
  sorry

theorem relative_noise_bound (p q p' q' : I → ℝ) (δ : ℝ) (hδ : δ<1)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hep : RelativeError δ p p') (heq : RelativeError δ q q') :
    |hilbert p' q'-hilbert p q| ≤ 2*noiseWidth δ := by
  sorry

theorem calibrated_noise_interval {J : Type*} [Fintype J] [Nonempty J]
    (M : RateMixture J) (L H δ : ℝ) (hLH : L<H) (hδ : δ<1)
    (hpositive : 0 < M.effective H)
    (u v p' q' : I → ℝ) (hu : InInterval L H u) (hv : InInterval L H v)
    (hdiam : finiteMax u=finiteMax v)
    (hep : RelativeError δ (M.mass ∘ u) p') (heq : RelativeError δ (M.mass ∘ v) q') :
    max 0 ((hilbert p' q'-2*noiseWidth δ)/M.effective L) ≤ tropical u v ∧
      tropical u v ≤ (hilbert p' q'+2*noiseWidth δ)/M.effective H := by
  sorry

theorem noise_bound_sharp (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ<1) :
    RelativeError δ (cherry 1 1) (cherry (1+δ) (1-δ)) ∧
    RelativeError δ (cherry 1 1) (cherry (1-δ) (1+δ)) ∧
    hilbert (cherry (1+δ) (1-δ)) (cherry (1-δ) (1+δ))=2*noiseWidth δ := by
  sorry

theorem gamma_calibration_iff (α L H a b : ℝ) (hα : 0<α) (hL : 0≤L)
    (hLH : L<H) (ha : 0≤a) (hb : 0≤b) :
    Calibration3 (gammaProfile α) L H a b ↔ a≤α/(α+H) ∧ α/(α+L)≤b := by
  sorry

theorem gamma_positive_saturation (α ε : ℝ) (hα : 0<α) (hε : 0<ε) :
    ∃ u v : Fin 3 → ℝ, Ultra3 u ∧ Ultra3 v ∧
      (∀ i, 0<u i ∧ 0<v i) ∧ finiteMax u=finiteMax v ∧ tropical u v=1 ∧
      hilbert (gammaKernel α ∘ u) (gammaKernel α ∘ v)<ε := by
  sorry

end EvolutionaryDistortionChallenge
