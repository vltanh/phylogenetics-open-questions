import Mathlib

noncomputable section
namespace SpiderPCA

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

end SpiderPCA
