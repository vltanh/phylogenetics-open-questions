import RadialDistributions.Center

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology

namespace RadialDistributionsChallenge

def spread {E : Type*} [Fintype E] [Nonempty E] (x : E → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x -
    Finset.univ.inf' Finset.univ_nonempty x

def tropicalDistance {E : Type*} [Fintype E] [Nonempty E]
    (x y : E → ℝ) : ℝ := spread (fun e => x e - y e)

def anchored {E : Type*} (x : E → ℝ) : Option E → ℝ
  | none => 0
  | some i => x i

def variation {E : Type*} [Fintype E] (x : E → ℝ) : ℝ := spread (anchored x)

def embed {E : Type*} {k : ℕ} (rank : E → Fin k) (h : Fin k → ℝ) : E → ℝ :=
  fun e => h (rank e)

def Separated {k : ℕ} (h : Fin k → ℝ) (δ : ℝ) : Prop :=
  ∀ i j, i < j → δ ≤ h j - h i

def closedCube {E : Type*} (r : ℝ) : Set (E → ℝ) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ r}

def openCube {E : Type*} (r : ℝ) : Set (E → ℝ) :=
  {x | ∀ i, 0 < x i ∧ x i < r}

def chamber (d : ℕ) (r : ℝ) : Set (Fin d → ℝ) :=
  {x | Monotone x ∧ x ∈ closedCube r}

/-- Rebase at a specified minimum; the exceptional coordinate changes sign. -/
def rebase {E : Type*} [DecidableEq E] (a : Option E) (x : E → ℝ) : E → ℝ :=
  match a with
  | none => x
  | some i => fun j => if j = i then -x i else x j - x i

def UniqueMinimum {E : Type*} (x : E → ℝ) (a : Option E) : Prop :=
  ∀ b, b ≠ a → anchored x a < anchored x b

def levels {d : ℕ} (x : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.cons 0 x

def orderedCone (d : ℕ) : Set (Fin d → ℝ) := {x | Monotone (levels x)}

def chartBall {E : Type*} [Fintype E] [Nonempty E] {d : ℕ}
    (rank : E → Fin (d + 1)) (a : E → ℝ) (r : ℝ) : Set (Fin d → ℝ) :=
  {x | x ∈ orderedCone d ∧ tropicalDistance a (embed rank (levels x)) ≤ r}

def fanBallVolume {J E : Type*} [Fintype J] [Fintype E] [Nonempty E] {d : ℕ}
    (rank : J → E → Fin (d + 1)) (a : E → ℝ) (r : ℝ) : ℝ≥0∞ :=
  ∑ j, volume (chartBall (rank j) a r)

/-- The count of uniform binary pair-merger histories, indexed by n=d+2. -/
def historyCount : ℕ → ℕ
  | 0 => 1
  | d + 1 => (d + 3).choose 2 * historyCount d

def radialKernel (p b r : ℝ) : ℝ := Real.exp (-b * r ^ p)

/-- Radial moment in dimension d; b=sigma^(-p). -/
def radialMoment (d : ℕ) (p b : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ ((d : ℝ) - 1) * radialKernel p b r

def gammaScale (d : ℕ) (p b : ℝ) : ℝ :=
  b ^ (-(d : ℝ) / p) * Real.Gamma (1 + (d : ℝ) / p)

def starNormalizer (d : ℕ) (p b : ℝ) : ℝ :=
  (historyCount d : ℝ) * gammaScale d p b / (d.factorial : ℝ)

def deepNormalizer (d : ℕ) (p b : ℝ) : ℝ :=
  ((d : ℝ) + 1) * gammaScale d p b

def shellWeight (p b r : ℝ) : ℝ :=
  p * b * r ^ (p - 1) * radialKernel p b r

/-- Layer-cake representation of the actual kernel integral; its identification with
the sum of chart integrals is standard Tonelli background, explicitly recorded in the paper. -/
def ballIntegral (p b : ℝ) (V : ℝ → ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), shellWeight p b r * V r

def fanNormalizer {J E : Type*} [Fintype J] [Fintype E] [Nonempty E] {d : ℕ}
    (rank : J → E → Fin (d + 1)) (p b : ℝ) (a : E → ℝ) : ℝ :=
  ballIntegral p b (fun r => (fanBallVolume rank a r).toReal)

def gammaCoordinateDensity (d : ℕ) (p q : ℝ) : ℝ :=
  q ^ ((d : ℝ) / p - 1) * Real.exp (-q) / Real.Gamma ((d : ℝ) / p)



private theorem historyCount_eq (d : ℕ) :
    historyCount d = RadialDistributions.historyCount d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [historyCount, RadialDistributions.historyCount, ih]

section GeometryTargets
variable {E : Type*} [Fintype E] [Nonempty E]

theorem within_cone_distance {k : ℕ} [NeZero k]
    (r : E → Fin k) (hr : Function.Surjective r) (h g : Fin k → ℝ) :
    tropicalDistance (embed r h) (embed r g) = spread (fun i => h i - g i) := by
  exact RadialDistributions.within_cone_distance r hr h g

theorem star_radius {d : ℕ} (r : E → Fin (d + 1))
    (hr : Function.Surjective r) (h : Fin (d + 1) → ℝ)
    (hmono : Monotone h) (hzero : h 0 = 0) :
    tropicalDistance (embed r h) (fun _ => 0) = h (Fin.last d) := by
  exact RadialDistributions.star_radius r hr h hmono hzero

theorem nearby_rank_rigidity {k : ℕ} (r s : E → Fin k)
    (hr : Function.Surjective r) (h g : Fin k → ℝ)
    (hg : Monotone g) (δ : ℝ) (hsep : Separated h δ)
    (hnear : tropicalDistance (embed r h) (embed s g) < δ) : r = s := by
  exact RadialDistributions.nearby_rank_rigidity r s hr h g hg δ hsep hnear

end GeometryTargets

section CubesTargets
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem rebase_involutive (a : Option E) : Function.Involutive (rebase a) := by
  exact RadialDistributions.rebase_involutive a

theorem volume_rebase (a : Option E) (s : Set (E → ℝ)) :
    volume (rebase a '' s) = volume s := by
  exact RadialDistributions.volume_rebase a s

theorem variation_ball_covered (r : ℝ) (hr : 0 ≤ r) (x : E → ℝ)
    (hx : variation x ≤ r) :
    ∃ a : Option E, ∃ y ∈ closedCube r, rebase a y = x := by
  exact RadialDistributions.variation_ball_covered r hr x hx

theorem variation_ball_volume [Nonempty E] (r : ℝ) (hr : 0 ≤ r) :
    volume {x : E → ℝ | variation x ≤ r} =
      ((Fintype.card E : ℝ≥0∞) + 1) * (ENNReal.ofReal r) ^ Fintype.card E := by
  exact RadialDistributions.variation_ball_volume r hr

end CubesTargets

section ChambersTargets

theorem chamber_volume (d : ℕ) (r : ℝ) :
    (d.factorial : ℝ≥0∞) * volume (chamber d r) =
      (ENNReal.ofReal r) ^ d := by
  exact RadialDistributions.chamber_volume d r

end ChambersTargets

section AtlasTargets

theorem cone_distance {E : Type*} [Fintype E] [Nonempty E] {d : ℕ}
    (rank : E → Fin (d + 1)) (hr : Function.Surjective rank) (x y : Fin d → ℝ) :
    tropicalDistance (embed rank (levels x)) (embed rank (levels y)) =
      variation (fun i => x i - y i) := by
  exact RadialDistributions.cone_distance rank hr x y

theorem fan_star_ball_volume {J E : Type*} [Fintype J] [Fintype E] [Nonempty E]
    {d : ℕ} (rank : J → E → Fin (d + 1))
    (hsurj : ∀ j, Function.Surjective (rank j)) (r : ℝ) (hr : 0 ≤ r) :
    (d.factorial : ℝ≥0∞) * fanBallVolume rank (fun _ => 0) r =
      (Fintype.card J : ℝ≥0∞) * (ENNReal.ofReal r) ^ d := by
  exact RadialDistributions.fan_star_ball_volume rank hsurj r hr

theorem variation_ball_stays_ordered {d : ℕ} (x y : Fin d → ℝ) (δ r : ℝ)
    (hsep : Separated (levels x) δ) (hrδ : r < δ)
    (hd : variation (fun i => x i - y i) ≤ r) : y ∈ orderedCone d := by
  exact RadialDistributions.variation_ball_stays_ordered x y δ r hsep hrδ hd

theorem fan_deep_ball_volume {J E : Type*} [Fintype J] [DecidableEq J]
    [Fintype E] [Nonempty E] {d : ℕ} [NeZero d]
    (rank : J → E → Fin (d + 1)) (hinj : Function.Injective rank)
    (hsurj : ∀ j, Function.Surjective (rank j)) (j : J)
    (x : Fin d → ℝ) (δ r : ℝ) (hsep : Separated (levels x) δ)
    (hr : 0 ≤ r) (hrδ : r < δ) :
    fanBallVolume rank (embed (rank j) (levels x)) r =
      ((d : ℝ≥0∞) + 1) * (ENNReal.ofReal r) ^ d := by
  exact RadialDistributions.fan_deep_ball_volume rank hinj hsurj j x δ r hsep hr hrδ

theorem fan_ball_volume_bound {J E : Type*} [Fintype J] [Fintype E] [Nonempty E]
    {d : ℕ} [NeZero d] (rank : J → E → Fin (d + 1))
    (hsurj : ∀ j, Function.Surjective (rank j)) (a : E → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    fanBallVolume rank a r ≤ (Fintype.card J : ℝ≥0∞) *
      (((d : ℝ≥0∞) + 1) * (ENNReal.ofReal (2 * r)) ^ d) := by
  exact RadialDistributions.fan_ball_volume_bound rank hsurj a r hr

end AtlasTargets

section RadialTargets

theorem radial_moment (d : ℕ) (hd : 0 < d) (p b : ℝ) (hp : 0 < p) (hb : 0 < b) :
    radialMoment d p b =
      b ^ (-(d : ℝ) / p) * (1 / p) * Real.Gamma ((d : ℝ) / p) := by
  exact RadialDistributions.radial_moment d hd p b hp hb

theorem dimension_radial_moment (d : ℕ) (hd : 0 < d) (p b : ℝ)
    (hp : 0 < p) (hb : 0 < b) :
    (d : ℝ) * radialMoment d p b = gammaScale d p b := by
  exact RadialDistributions.dimension_radial_moment d hd p b hp hb

theorem shell_power_integral (d : ℕ) (p b : ℝ) (hp : 0 < p) (hb : 0 < b) :
    (∫ r in Ioi (0 : ℝ), shellWeight p b r * r ^ d) = gammaScale d p b := by
  exact RadialDistributions.shell_power_integral d p b hp hb

theorem fan_star_normalizer {J E : Type*} [Fintype J] [Fintype E] [Nonempty E]
    {d : ℕ} (rank : J → E → Fin (d + 1))
    (hsurj : ∀ j, Function.Surjective (rank j))
    (p b : ℝ) (hp : 0 < p) (hb : 0 < b) :
    fanNormalizer rank p b (fun _ => 0) =
      (Fintype.card J : ℝ) * gammaScale d p b / (d.factorial : ℝ) := by
  exact RadialDistributions.fan_star_normalizer rank hsurj p b hp hb

theorem gamma_coordinate_density (d : ℕ) (p q : ℝ) (hq : 0 ≤ q) :
    gammaCoordinateDensity d p q = ProbabilityTheory.gammaPDFReal ((d : ℝ) / p) 1 q := by
  exact RadialDistributions.gamma_coordinate_density d p q hq

theorem gamma_sampler_probability (d : ℕ) (hd : 0 < d) (p : ℝ) (hp : 0 < p) :
    IsProbabilityMeasure (ProbabilityTheory.gammaMeasure ((d : ℝ) / p) 1) := by
  exact RadialDistributions.gamma_sampler_probability d hd p hp

theorem gammaScale_sigma (d : ℕ) (p σ : ℝ) (hp : 0 < p) (hσ : 0 < σ) :
    gammaScale d p (σ ^ (-p)) = σ ^ d * Real.Gamma (1 + (d : ℝ) / p) := by
  exact RadialDistributions.gammaScale_sigma d p σ hp hσ

end RadialTargets

section HistoriesTargets

theorem history_factorial_identity (d : ℕ) :
    (historyCount d : ℝ) * (2 : ℝ) ^ (d + 1) =
      ((d + 2).factorial : ℝ) * ((d + 1).factorial : ℝ) := by
  rw [historyCount_eq]
  exact RadialDistributions.history_factorial_identity d

theorem center_normalizer_ratio (d : ℕ) (hd : 0 < d) (p b : ℝ)
    (hp : 0 < p) (hb : 0 < b) :
    starNormalizer d p b / deepNormalizer d p b =
      ((d + 2).factorial : ℝ) / (2 : ℝ) ^ (d + 1) := by
  unfold starNormalizer
  rw [historyCount_eq]
  exact RadialDistributions.center_normalizer_ratio d hd p b hp hb

theorem center_normalizer_ratio_gt_one (d : ℕ) (hd : 0 < d) (p b : ℝ)
    (hp : 0 < p) (hb : 0 < b) :
    1 < starNormalizer d p b / deepNormalizer d p b := by
  unfold starNormalizer
  rw [historyCount_eq]
  exact RadialDistributions.center_normalizer_ratio_gt_one d hd p b hp hb

end HistoriesTargets

section CenterTargets

theorem ballIntegral_deep_limit (d : ℕ) (p b δ C c : ℝ)
    (hp : 0 < p) (hb : 0 < b) (hδ : 0 < δ)
    (V : ℝ → ℝ → ℝ)
    (hmeas : ∀ t, 0 ≤ t → AEStronglyMeasurable
      (fun r => shellWeight p b r * V t r) (volume.restrict (Ioi (0 : ℝ))))
    (hbound : ∀ t, 0 ≤ t → ∀ r, 0 < r → 0 ≤ V t r ∧ V t r ≤ C * r ^ d)
    (hlocal : ∀ t, 0 ≤ t → ∀ r, 0 < r → r < t * δ → V t r = c * r ^ d) :
    Tendsto (fun t => ballIntegral p b (V t)) atTop (𝓝 (c * gammaScale d p b)) := by
  exact RadialDistributions.ballIntegral_deep_limit d p b δ C c hp hb hδ V hmeas hbound hlocal

theorem fan_ball_finite {J E : Type*} [Fintype J] [Fintype E] [Nonempty E]
    {d : ℕ} [NeZero d] (rank : J → E → Fin (d + 1))
    (hsurj : ∀ j, Function.Surjective (rank j)) (a : E → ℝ) (r : ℝ) :
    fanBallVolume rank a r ≠ ⊤ := by
  exact RadialDistributions.fan_ball_finite rank hsurj a r

theorem fan_center_limit {J E : Type*} [Fintype J] [DecidableEq J]
    [Fintype E] [Nonempty E] {d : ℕ} [NeZero d]
    (rank : J → E → Fin (d + 1)) (hinj : Function.Injective rank)
    (hsurj : ∀ j, Function.Surjective (rank j)) (j : J)
    (x : Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ) (hsep : Separated (levels x) δ)
    (p b : ℝ) (hp : 0 < p) (hb : 0 < b) :
    Tendsto (fun t => fanNormalizer rank p b
      (embed (rank j) (levels (fun i => t * x i)))) atTop
      (𝓝 (deepNormalizer d p b)) := by
  exact RadialDistributions.fan_center_limit rank hinj hsurj j x δ hδ hsep p b hp hb

end CenterTargets

end RadialDistributionsChallenge
