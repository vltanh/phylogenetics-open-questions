import Mathlib

/-! Definitions shared verbatim with the independent Palomar Challenge.
The input to the exact endpoint optimizer is a finite list of scalar projection
coordinates. The geometry supplying those coordinates is explicitly outside
these definitions. -/
noncomputable section
namespace SegmentLDA
open scoped BigOperators

abbrev V3 := Fin 3 → ℝ

def dot3 (u v : V3) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def clip (a b t : ℝ) : ℝ := min (max t a) b

def mean {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  (∑ i, x i) / Fintype.card ι

def scatter {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∑ i, (x i - mean x) ^ 2

def contrast {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (y : κ → ℝ) : ℝ := mean x - mean y

def fisher {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (y : κ → ℝ) : ℝ :=
  contrast x y ^ 2 / (scatter x + scatter y)

/-- Only positive-scatter values belong to the original real-ratio domain. -/
def StrictDomain {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (y : κ → ℝ) : Prop := 0 < scatter x + scatter y

/-- An infinite-score certificate; this is not Lean's real division by zero. -/
def PerfectSeparation {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (y : κ → ℝ) : Prop :=
  scatter x + scatter y = 0 ∧ contrast x y ≠ 0

def quadratic {ι : Type*} [Fintype ι] (rows : ι → V3) (w : V3) : ℝ :=
  ∑ i, dot3 (rows i) w ^ 2

def derivative {ι : Type*} [Fintype ι] (rows : ι → V3) (w h : V3) : ℝ :=
  2 * ∑ i, dot3 (rows i) w * dot3 (rows i) h

def Cone {κ : Type*} (guards : κ → V3) (w : V3) : Prop :=
  ∀ k, 0 ≤ dot3 (guards k) w

/-- A KKT certificate stated as a linear-functional identity. Checking this
identity on the three coordinate basis vectors is equivalent. -/
structure Certificate {ι κ : Type*} [Fintype ι] [Fintype κ]
    (rows : ι → V3) (guards : κ → V3) (ell : V3) (s : ℝ)
    (w : V3) (mu : κ → ℝ) (nu : ℝ) : Prop where
  feasible : Cone guards w
  normalized : dot3 ell w = s
  dual_nonneg : ∀ k, 0 ≤ mu k
  complementary : ∀ k, mu k * dot3 (guards k) w = 0
  stationary : ∀ h : V3, derivative rows w h =
    (∑ k, mu k * dot3 (guards k) h) + nu * dot3 ell h

structure Cell (al ah bl bh : ℝ) (w : V3) : Prop where
  scale_nonneg : 0 ≤ w 2
  lower_left : al * w 2 ≤ w 0
  upper_left : w 0 ≤ ah * w 2
  lower_right : bl * w 2 ≤ w 1
  upper_right : w 1 ≤ bh * w 2
  ordered : w 0 ≤ w 1

def scaled (t : ℝ) (w : V3) : V3 := fun j => t * w j

def leftRow : V3 := ![1, 0, 0]
def middleRow (t : ℝ) : V3 := ![0, 0, t]
def rightRow : V3 := ![0, 1, 0]
def endpointVector (a b : ℝ) : V3 := ![a, b, 1]

def rowMean {ι : Type*} [Fintype ι] (rows : ι → V3) : V3 :=
  fun j => mean (fun i => rows i j)

def residualRows {ι : Type*} [Fintype ι] (rows : ι → V3) : ι → V3 :=
  fun i j => rows i j - rowMean rows j

def combinedRows {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → V3) (b : κ → V3) : Sum ι κ → V3 :=
  Sum.elim (residualRows a) (residualRows b)

def differenceRow {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → V3) (b : κ → V3) : V3 :=
  fun k => rowMean a k - rowMean b k

inductive Role where
  | left | middle | right
  deriving DecidableEq, Fintype

def roleOf (a b t : ℝ) : Role :=
  if t ≤ a then .left else if b ≤ t then .right else .middle

def roleRow (t : ℝ) : Role → V3
  | .left => leftRow
  | .middle => middleRow t
  | .right => rightRow

def Compatible (a b t : ℝ) : Role → Prop
  | .left => t ≤ a
  | .middle => a ≤ t ∧ t ≤ b
  | .right => b ≤ t

def starDistance (ray ray' : ℕ) (r r' : ℝ) : ℝ :=
  if ray = ray' then |r - r'| else r + r'

/-- The polynomial path formula is minimized over all its chain witnesses. -/
def DistanceGraph {X : Type*} (path : X → X → ℝ → Prop)
    (a b : X) (r : ℝ) : Prop :=
  path a b r ∧ ∀ s, path a b s → r ≤ s

def OnMetricSegment {X : Type*} (d : X → X → ℝ) (a b z : X) : Prop :=
  d a z + d z b = d a b

def MetricProjection {X : Type*} (d : X → X → ℝ) (a b x z : X) : Prop :=
  OnMetricSegment d a b z ∧
    ∀ w, OnMetricSegment d a b w → d x z ≤ d x w

/-- The actual distance/minimum formula used by the global compiler. -/
def ProjectionGraph {X : Type*} (path : X → X → ℝ → Prop)
    (a b x z : X) : Prop :=
  ∃ L t u r : ℝ,
    DistanceGraph path a b L ∧ DistanceGraph path a z t ∧
    DistanceGraph path z b u ∧ DistanceGraph path x z r ∧ t + u = L ∧
    ¬ ∃ (w : X) (e f h : ℝ), DistanceGraph path a w e ∧
      DistanceGraph path w b f ∧ DistanceGraph path x w h ∧
      e + f = L ∧ h < r

/-- First-order characterization of a finite supremum, including nonattainment. -/
def SupremumFormula (S : ℝ → Prop) (u : ℝ) : Prop :=
  (∀ r, S r → r ≤ u) ∧
    ∀ ε, 0 < ε → ∃ r, S r ∧ u - ε < r

def EmptyScore (S : ℝ → Prop) : Prop := ∀ r, ¬ S r
def UnboundedScore (S : ℝ → Prop) : Prop := ∀ b, ∃ r, S r ∧ b < r
def AttainedScore (S : ℝ → Prop) : Prop := ∃ u, SupremumFormula S u ∧ S u
def UnattainedScore (S : ℝ → Prop) : Prop := ∃ u, SupremumFormula S u ∧ ¬ S u

end SegmentLDA
