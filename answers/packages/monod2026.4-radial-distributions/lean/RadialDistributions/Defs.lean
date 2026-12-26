import Mathlib

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology

namespace RadialDistributions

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

end RadialDistributions
