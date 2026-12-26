import Mathlib

noncomputable section
namespace SpiderPCAChallenge

section Definitions
variable {α : Type*} [eqAlpha : DecidableEq α]

/-- Radius-zero representatives denote the same spine point. -/
structure Point (α : Type*) where
  ray : α
  radius : ℝ

structure Datum (α : Type*) where
  point : Point α
  weight : ℝ

def Valid (D : List (Datum α)) : Prop :=
  ∀ x ∈ D, 0 ≤ x.point.radius ∧ 0 ≤ x.weight

def squaredDistance (x y : Point α) : ℝ :=
  if x.ray = y.ray then (x.radius - y.radius)^2
  else (x.radius + y.radius)^2

def CrossMem (i j : α) (a b : ℝ) (x : Point α) : Prop :=
  (x.ray = i ∧ 0 ≤ x.radius ∧ x.radius ≤ a) ∨
  (x.ray = j ∧ 0 ≤ x.radius ∧ x.radius ≤ b)

def crossResidual (i j : α) (a b : ℝ) (x : Point α) : ℝ :=
  if x.ray = i then (max (x.radius - a) 0)^2
  else if x.ray = j then (max (x.radius - b) 0)^2 else x.radius^2

def withinResidual (i : α) (a b : ℝ) (x : Point α) : ℝ :=
  if x.ray = i then (max (a - x.radius) 0 + max (x.radius - b) 0)^2
  else (x.radius + a)^2

def total (D : List (Datum α)) : ℝ :=
  (D.map fun x => x.weight * x.point.radius^2).sum

def score (D : List (Datum α)) (i : α) : ℝ :=
  (D.map fun x => if x.point.ray = i then x.weight * x.point.radius^2 else 0).sum

def crossLoss (D : List (Datum α)) (i j : α) (a b : ℝ) : ℝ :=
  (D.map fun x => x.weight * crossResidual i j a b x.point).sum

def withinLoss (D : List (Datum α)) (i : α) (a b : ℝ) : ℝ :=
  (D.map fun x => x.weight * withinResidual i a b x.point).sum

def penalty (D : List (Datum α)) (i : α) (a : ℝ) : ℝ :=
  (D.map fun x => if x.point.ray = i then
    x.weight * (max (x.point.radius - a) 0)^2 else 0).sum

def TopPair (s : α → ℝ) (i j : α) : Prop :=
  i ≠ j ∧ ∀ k l, k ≠ l → s k + s l ≤ s i + s j

def Capped (D : List (Datum α)) (i : α) (a : ℝ) : Prop :=
  ∀ x ∈ D, x.point.ray = i → 0 < x.weight → x.point.radius ≤ a

/-- Zero is included, so the empty-ray convention is explicit. -/
def envelope (xs : List (Point α)) (j : α) : ℝ :=
  xs.foldr (fun x z => max (if x.ray = j then x.radius else 0) z) 0

def supportPoints (D : List (Datum α)) : List (Point α) :=
  (D.filter fun x => 0 < x.weight).map Datum.point

def supportEnvelope (D : List (Datum α)) (j : α) : ℝ := envelope (supportPoints D) j

def InBox (s lo hi : α → ℝ) : Prop := ∀ i, lo i ≤ s i ∧ s i ≤ hi i

def DominatesOutside (s : α → ℝ) (i j : α) : Prop :=
  ∀ k, k ≠ i → k ≠ j → s k ≤ s i ∧ s k ≤ s j

/-- The three-ray continuous witness has conditional Uniform(0,1) radius.
This is its evaluated integral objective; the integral bridge is stated in the paper. -/
def witnessProbability (i : Fin 3) : ℝ := if i = 0 then 1/2 else if i = 1 then 1/3 else 1/6

def witnessRisk (i j : Fin 3) (a b : ℝ) : ℝ :=
  ∑ k : Fin 3, witnessProbability k *
    (if k = i then (max (1-a) 0)^3 / 3
     else if k = j then (max (1-b) 0)^3 / 3 else 1/3)

/-- Squared projection distance to the image of a parametrized locus.
The parameter type is nonempty in every theorem using this definition. -/
def locusLoss {X W : Type*} [instPseudoMetricSpaceX : PseudoMetricSpace X] (b : W → X) (x : X) : ℝ :=
  (Metric.infDist x (Set.range b)) ^ 2

/-- A cell is retained when its empirical lower bound cannot be separated
from any competing empirical upper bound at the stated statistical/geometric errors. -/
def RetainedCell {G : Type*} (lo hi : G → ℝ) (t a : ℝ) (g : G) : Prop :=
  ∀ h, lo g ≤ hi h + 2 * t + a

/-- The finite union of retained parameter cells. No representative is selected. -/
def confidenceCells {Θ G : Type*} (near : Θ → G → Prop)
    (lo hi : G → ℝ) (t a : ℝ) : Set Θ :=
  {θ | ∃ g, near θ g ∧ RetainedCell lo hi t a g}

/-- The centered empirical mean. Samples need not have a common mean. -/
def centeredAverage {Ω : Type*} [instMeasurableSpaceΩ : MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {n : ℕ} (Y : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i, (Y i ω - ∫ z, Y i z ∂μ)) / n
end Definitions
section
variable {α : Type*} [eqAlpha : DecidableEq α]
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem cross_projection (i j : α) (hij : i ≠ j) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (x : Point α) (hx : 0 ≤ x.radius) :
    (∀ y, CrossMem i j a b y → crossResidual i j a b x ≤ squaredDistance x y) ∧
    ∃ y, CrossMem i j a b y ∧ squaredDistance x y = crossResidual i j a b x := by
  sorry

end

section
variable {α : Type*} [eqAlpha : DecidableEq α]
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem score_decomposition (D : List (Datum α)) (i j : α) (hij : i ≠ j) (a b : ℝ) :
    crossLoss D i j a b = total D - score D i - score D j + penalty D i a + penalty D j b := by
  sorry

end

section
variable {α : Type*} [eqAlpha : DecidableEq α]
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem within_lower_bound (D : List (Datum α)) (hD : Valid D) (i : α)
    (a b : ℝ) (ha : 0 ≤ a) : total D - score D i ≤ withinLoss D i a b := by
  sorry

end

section
variable {α : Type*} [eqAlpha : DecidableEq α]
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem capped_loss (D : List (Datum α)) (hD : Valid D) (i j : α) (hij : i ≠ j)
    (a b : ℝ) (ha : Capped D i a) (hb : Capped D j b) :
    crossLoss D i j a b = total D - score D i - score D j := by
  sorry

end

section
variable {α : Type*} [eqAlpha : DecidableEq α]
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem loss_equality_iff (D : List (Datum α)) (hD : Valid D) (i j : α)
    (hij : i ≠ j) (a b : ℝ) :
    crossLoss D i j a b = total D - score D i - score D j ↔
      Capped D i a ∧ Capped D j b := by
  sorry

end

section
variable {α : Type*} [eqAlpha : DecidableEq α]
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem canonical_cap_iff (D : List (Datum α)) (j : α) (a : ℝ) (ha : 0 ≤ a) :
    Capped D j a ↔ supportEnvelope D j ≤ a := by
  sorry

end

section
variable {α : Type*} [eqAlpha : DecidableEq α]
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem top_pair_iff (s : α → ℝ) (i j : α) (hij : i ≠ j) :
    TopPair s i j ↔ DominatesOutside s i j := by
  sorry

end

section
variable {α : Type*} [eqAlpha : DecidableEq α]
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem top_pair_exists [instFintypeα : Fintype α] (s : α → ℝ) (i j : α) (hij : i ≠ j) :
    ∃ a b, TopPair s a b := by
  sorry

end

section
variable {α : Type*} [eqAlpha : DecidableEq α]
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem global_fit (D : List (Datum α)) (hD : Valid D) (i j : α)
    (ht : TopPair (score D) i j) (a b : ℝ) (hi : Capped D i a) (hj : Capped D j b) :
    crossLoss D i j a b = total D-score D i-score D j ∧
    (∀ k l c d, k ≠ l → crossLoss D i j a b ≤ crossLoss D k l c d) ∧
    (∀ k c d, 0 ≤ c → crossLoss D i j a b ≤ withinLoss D k c d) := by
  sorry

end

section
variable {α : Type*} [eqAlpha : DecidableEq α]
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem crossing_optimal_iff (D : List (Datum α)) (hD : Valid D) (i j : α)
    (hij : i ≠ j) (a b : ℝ) :
    (∀ k l c d, k ≠ l → 0 ≤ c → 0 ≤ d →
      crossLoss D i j a b ≤ crossLoss D k l c d) ↔
      TopPair (score D) i j ∧ Capped D i a ∧ Capped D j b := by
  sorry

end

section
variable {α : Type*} [eqAlpha : DecidableEq α]
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem no_single_ray_optimum (D : List (Datum α)) (hD : Valid D) (i j : α)
    (ht : TopPair (score D) i j) (hi : 0 < score D i) (hj : 0 < score D j)
    (a b : ℝ) (hca : Capped D i a) (hcb : Capped D j b)
    (k : α) (c d : ℝ) (hc : 0 ≤ c) :
    crossLoss D i j a b < withinLoss D k c d := by
  sorry

end

section
variable {α : Type*} [eqAlpha : DecidableEq α]
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem robust_pair_iff (lo hi : α → ℝ) (hbox : ∀ k, lo k ≤ hi k)
    (i j : α) (hij : i ≠ j) :
    (∀ s, InBox s lo hi → TopPair s i j) ↔
      (∀ k, k ≠ i → k ≠ j → hi k ≤ lo i ∧ hi k ≤ lo j) := by
  sorry

end

section
variable {α : Type*} [eqAlpha : DecidableEq α]
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem gap_stability (s sh : α → ℝ) (i j : α) (hij : i ≠ j) (ε : ℝ)
    (herr : ∀ k, |sh k-s k| ≤ ε)
    (hgap : ∀ k, k ≠ i → k ≠ j → s k+2*ε ≤ s i ∧ s k+2*ε ≤ s j) :
    TopPair sh i j := by
  sorry

end

section
variable {α : Type*} [eqAlpha : DecidableEq α]
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem resampling_envelope (xs ys : List (Point α))
    (h : ∀ y ∈ ys, y ∈ xs) (j : α) : envelope ys j ≤ envelope xs j := by
  sorry

end

section
variable {α : Type*} [eqAlpha : DecidableEq α]
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem endpoint_band_misses (xs : List (Point α)) (j : α) (R : ℝ) (hR : 0 < R)
    (hxs : ∀ x ∈ xs, x.ray = j → x.radius < R) (C : Set ℝ)
    (hC : C ⊆ Set.Iic (envelope xs j)) : R ∉ C := by
  sorry

end

section
variable {α : Type*} [eqAlpha : DecidableEq α]
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem zero_endpoint_coverage {Ω : Type*} [instMeasurableSpaceΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (xs : Ω → List (Point α)) (j : α) (R : ℝ) (hR : 0 < R)
    (hxs : ∀ᵐ ω ∂μ, ∀ x ∈ xs ω, x.ray = j → x.radius < R)
    (C : Ω → Set ℝ) (hC : ∀ ω, C ω ⊆ Set.Iic (envelope (xs ω) j)) :
    μ {ω | R ∈ C ω} = 0 := by
  sorry

end

section
variable {α : Type*} [eqAlpha : DecidableEq α]
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem calibrated_maximum_bound {Ω : Type*} [instMeasurableSpaceΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (M : Ω → ℝ) (R q : ℝ) (m : ℕ) (hR : 0 < R) (hq : 0 < q) (hq1 : q ≤ 1)
    (hCDF : ∀ t, 0 < t → t ≤ R → μ {ω | M ω < t} = (ENNReal.ofReal (t / R))^m) :
    μ {ω | M ω / q < R} = (ENNReal.ofReal q)^m := by
  sorry

end

section
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem witness_minimum (i j : Fin 3) (hij : i ≠ j) (a b : ℝ) :
    (1:ℝ)/18 ≤ witnessRisk i j a b := by
  sorry

end

section
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem witness_equality (i j : Fin 3) (hij : i ≠ j) (a b : ℝ) :
    witnessRisk i j a b = (1:ℝ)/18 ↔
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) ∧ 1 ≤ a ∧ 1 ≤ b := by
  sorry

end

section
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem locus_residual_comparison {X W Z : Type*} [instPseudoMetricSpaceX : PseudoMetricSpace X]
    [instNonemptyW : Nonempty W] [instNonemptyZ : Nonempty Z] (b : W → X) (c : Z → X) (x : X) (ρ : ℝ)
    (hmatch : ∀ z, ∃ w, dist (c z) (b w) ≤ ρ) :
    Metric.infDist x (Set.range b) ≤ Metric.infDist x (Set.range c) + ρ := by
  sorry

end

section
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem locus_hausdorff_bound {X W : Type*} [instPseudoMetricSpaceX : PseudoMetricSpace X]
    (b c : W → X) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmatch : ∀ w, dist (b w) (c w) ≤ δ) :
    Metric.hausdorffDist (Set.range b) (Set.range c) ≤ δ := by
  sorry

end

section
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem locus_loss_stability {X W Z : Type*} [instPseudoMetricSpaceX : PseudoMetricSpace X]
    [instNonemptyW : Nonempty W] [instNonemptyZ : Nonempty Z] (b : W → X) (c : Z → X) (x : X)
    {D ρ : ℝ} (hρ : 0 ≤ ρ)
    (hb : ∀ w, dist x (b w) ≤ D) (hc : ∀ z, dist x (c z) ≤ D)
    (hbc : ∀ w, ∃ z, dist (b w) (c z) ≤ ρ)
    (hcb : ∀ z, ∃ w, dist (c z) (b w) ≤ ρ) :
    |locusLoss b x - locusLoss c x| ≤ 2 * D * ρ := by
  sorry

end

section
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem weighted_objective_lipschitz {X I : Type*} [instPseudoMetricSpaceX : PseudoMetricSpace X] [instFintypeI : Fintype I]
    (w : I → ℝ) (v : I → X) (o z y : X) {S : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hv : ∀ i, dist (v i) o ≤ S) (hz : dist z o ≤ S) (hy : dist y o ≤ S) :
    |(∑ i, w i * dist z (v i) ^ 2) - (∑ i, w i * dist y (v i) ^ 2)| ≤
      4 * S * dist z y := by
  sorry

end

section
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem barycenter_net_certificate {X : Type*} [instPseudoMetricSpaceX : PseudoMetricSpace X]
    (F : X → ℝ) (b near best : X) {L h β : ℝ} (hL : 0 ≤ L) (hβ : 0 ≤ β)
    (hvariance : dist best b ^ 2 ≤ F best - F b)
    (hnear : dist near b ≤ h) (hlip : F near - F b ≤ L * dist near b)
    (hbest : F best ≤ F near) (hmesh : L * h ≤ β ^ 2) :
    dist best b ≤ β := by
  sorry

end

section
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem approximate_locus_matching {X W G : Type*} [instPseudoMetricSpaceX : PseudoMetricSpace X]
    (b : W → X) (weights : G → W) (approx : G → X) {κ β : ℝ}
    (hκ : 0 ≤ κ)
    (hnet : ∀ w, ∃ g, dist (b w) (b (weights g)) ≤ κ)
    (happrox : ∀ g, dist (approx g) (b (weights g)) ≤ β) :
    (∀ w, ∃ g, dist (b w) (approx g) ≤ κ + β) ∧
    (∀ g, ∃ w, dist (approx g) (b w) ≤ κ + β) := by
  sorry

end

section
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem trimming_preserves_loss {X : Type*} [instPseudoMetricSpaceX : PseudoMetricSpace X]
    (S T : Set X) (π : X → X) (x : X) (hsub : T ⊆ S)
    (hproj : π x ∈ T) (hnearest : dist x (π x) = Metric.infDist x S) :
    Metric.infDist x T = Metric.infDist x S := by
  sorry

end

section
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem projection_three_radius_bound {X : Type*} [instPseudoMetricSpaceX : PseudoMetricSpace X]
    [instMeasurableSpaceX : MeasurableSpace X] (μ : MeasureTheory.Measure X) [instIsProbabilityMeasureμ : MeasureTheory.IsProbabilityMeasure μ]
    (S : Set X) (π : X → X) (o : X) {R : ℝ} (hR : 0 ≤ R)
    (hsupport : ∀ᵐ x ∂μ, dist x o ≤ R)
    (hint : MeasureTheory.Integrable (fun x => (Metric.infDist x S) ^ 2) μ)
    (hrisk : (∫ x, (Metric.infDist x S) ^ 2 ∂μ) ≤ R ^ 2)
    (hnearest : dist o (π o) = Metric.infDist o S)
    (hnonexp : ∀ x, dist (π x) (π o) ≤ dist x o) :
    ∀ x, dist x o ≤ R → dist (π x) o ≤ 3 * R := by
  sorry

end

section
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem compact_reduction_attains {Θ : Type*} [instTopologicalSpaceΘ : TopologicalSpace Θ]
    (K : Set Θ) (F : Θ → ℝ) (hK : IsCompact K) (hne : K.Nonempty)
    (hF : ContinuousOn F K) (hreduce : ∀ θ, ∃ v ∈ K, F v ≤ F θ) :
    ∃ v ∈ K, ∀ θ, F v ≤ F θ := by
  sorry

end

section
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem net_uniform_deviation {Θ G : Type*} (P E : Θ → ℝ) (center : G → Θ)
    (near : Θ → G → Prop) {a t : ℝ}
    (hcover : ∀ θ, ∃ g, near θ g)
    (hP : ∀ θ g, near θ g → |P θ - P (center g)| ≤ a)
    (hE : ∀ θ g, near θ g → |E θ - E (center g)| ≤ a)
    (hgrid : ∀ g, |E (center g) - P (center g)| ≤ t) :
    ∀ θ, |E θ - P θ| ≤ t + 2 * a := by
  sorry

end

section
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem argmin_risk_confidence {Θ : Type*} (P E : Θ → ℝ) {ε : ℝ}
    (hdev : ∀ θ, |E θ - P θ| ≤ ε) :
    (∀ θ, (∀ v, P θ ≤ P v) → ∀ v, E θ ≤ E v + 2 * ε) ∧
    (∀ θ θstar, (∀ v, E θ ≤ E v + 2 * ε) →
      P θ ≤ P θstar + 4 * ε) := by
  sorry

end

section
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem confidence_cells_cover {Θ G : Type*} (P : Θ → ℝ) (E lo hi : G → ℝ)
    (center : G → Θ) (near : Θ → G → Prop) {a t : ℝ}
    (hcover : ∀ θ, ∃ g, near θ g)
    (hlocal : ∀ θ g, near θ g → |P θ - P (center g)| ≤ a)
    (hgrid : ∀ g, |E g - P (center g)| ≤ t)
    (hinterval : ∀ g, lo g ≤ E g ∧ E g ≤ hi g) :
    ∀ θstar, (∀ θ, P θstar ≤ P θ) → θstar ∈ confidenceCells near lo hi t a := by
  sorry

end

section
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem confidence_cells_excess {Θ G : Type*} (P : Θ → ℝ) (E lo hi : G → ℝ)
    (center : G → Θ) (near : Θ → G → Prop) {a t η : ℝ}
    (hcover : ∀ θ, ∃ g, near θ g)
    (hlocal : ∀ θ g, near θ g → |P θ - P (center g)| ≤ a)
    (hgrid : ∀ g, |E g - P (center g)| ≤ t)
    (hinterval : ∀ g, lo g ≤ E g ∧ E g ≤ hi g)
    (hwidth : ∀ g, hi g - lo g ≤ η) :
    ∀ θ θstar, θ ∈ confidenceCells near lo hi t a →
      P θ ≤ P θstar + 4 * t + 3 * a + 2 * η := by
  sorry

end

section
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem confidence_cells_margin {Θ G : Type*} (P : Θ → ℝ) (θstar : Θ)
    (near : Θ → G → Prop) (lo hi : G → ℝ) (t a η : ℝ)
    (distanceToTarget : Θ → ℝ) {r gap : ℝ}
    (hregret : ∀ θ ∈ confidenceCells near lo hi t a,
      P θ ≤ P θstar + 4 * t + 3 * a + 2 * η)
    (hmargin : ∀ θ, r ≤ distanceToTarget θ → P θstar + gap ≤ P θ)
    (hgap : 4 * t + 3 * a + 2 * η < gap) :
    ∀ θ ∈ confidenceCells near lo hi t a, distanceToTarget θ < r := by
  sorry

end

section
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem subgaussian_absolute_tail {Ω : Type*} [instMeasurableSpaceΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [instIsProbabilityMeasureμ : IsProbabilityMeasure μ] (Z : Ω → ℝ) {c : ℝ≥0}
    (hZ : HasSubgaussianMGF Z c μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t < |Z ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * c)) := by
  sorry

end

section
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem bounded_average_tail {Ω : Type*} [instMeasurableSpaceΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [instIsProbabilityMeasureμ : IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (Y : Fin n → Ω → ℝ) {B t : ℝ} (hB : 0 < B) (ht : 0 ≤ t)
    (hindep : iIndepFun Y μ) (hmeas : ∀ i, AEMeasurable (Y i) μ)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc 0 B) :
    μ.real {ω | t < |centeredAverage μ Y ω|} ≤
      2 * Real.exp (-2 * n * t ^ 2 / B ^ 2) := by
  sorry

end

section
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem centered_average_common_mean {Ω : Type*} [instMeasurableSpaceΩ : MeasurableSpace Ω]
    (μ : Measure Ω) {n : ℕ} (hn : 0 < n) (Y : Fin n → Ω → ℝ) (m : ℝ)
    (hmean : ∀ i, (∫ z, Y i z ∂μ) = m) :
    ∀ ω, centeredAverage μ Y ω = (∑ i, Y i ω) / n - m := by
  sorry

end

section
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem finite_grid_tail {Ω G : Type*} [instMeasurableSpaceΩ : MeasurableSpace Ω] [instFintypeG : Fintype G]
    (μ : Measure Ω) [instIsProbabilityMeasureμ : IsProbabilityMeasure μ] (error : G → Ω → ℝ) (t b : ℝ)
    (htail : ∀ g, μ.real {ω | t < |error g ω|} ≤ b) :
    μ.real {ω | ∃ g, t < |error g ω|} ≤ Fintype.card G * b := by
  sorry

end

section
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem confidence_cells_coverage_probability {Ω Θ G : Type*}
    [instMeasurableSpaceΩ : MeasurableSpace Ω] [instFintypeG : Fintype G] (μ : Measure Ω) [instIsProbabilityMeasureμ : IsProbabilityMeasure μ]
    (P : Θ → ℝ) (E lo hi : Ω → G → ℝ) (center : G → Θ)
    (near : Θ → G → Prop) {a t b : ℝ}
    (hcover : ∀ θ, ∃ g, near θ g)
    (hlocal : ∀ θ g, near θ g → |P θ - P (center g)| ≤ a)
    (hinterval : ∀ ω g, lo ω g ≤ E ω g ∧ E ω g ≤ hi ω g)
    (htail : ∀ g, μ.real {ω | t < |E ω g - P (center g)|} ≤ b) :
    μ.real {ω | ¬ ∀ θstar, (∀ θ, P θstar ≤ P θ) →
      θstar ∈ confidenceCells near (lo ω) (hi ω) t a} ≤ Fintype.card G * b := by
  sorry

end

section
open scoped NNReal
open MeasureTheory ProbabilityTheory

theorem bounded_loss_confidence_coverage {Ω Θ G : Type*}
    [instMeasurableSpaceΩ : MeasurableSpace Ω] [instFintypeG : Fintype G] (μ : Measure Ω) [instIsProbabilityMeasureμ : IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (Y : G → Fin n → Ω → ℝ)
    (P : Θ → ℝ) (lo hi : Ω → G → ℝ) (center : G → Θ)
    (near : Θ → G → Prop) {a t B : ℝ} (hB : 0 < B) (ht : 0 ≤ t)
    (hcover : ∀ θ, ∃ g, near θ g)
    (hlocal : ∀ θ g, near θ g → |P θ - P (center g)| ≤ a)
    (hindep : ∀ g, iIndepFun (Y g) μ)
    (hmeas : ∀ g i, AEMeasurable (Y g i) μ)
    (hbound : ∀ g i, ∀ᵐ ω ∂μ, Y g i ω ∈ Set.Icc 0 B)
    (hmean : ∀ g i, (∫ z, Y g i z ∂μ) = P (center g))
    (hinterval : ∀ ω g, lo ω g ≤ (∑ i, Y g i ω) / n ∧
      (∑ i, Y g i ω) / n ≤ hi ω g) :
    μ.real {ω | ¬ ∀ θstar, (∀ θ, P θstar ≤ P θ) →
      θstar ∈ confidenceCells near (lo ω) (hi ω) t a} ≤
        2 * Fintype.card G * Real.exp (-2 * n * t ^ 2 / B ^ 2) := by
  sorry

end



end SpiderPCAChallenge
