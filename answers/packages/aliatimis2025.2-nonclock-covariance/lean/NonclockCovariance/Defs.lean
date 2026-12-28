module

public import Mathlib

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix.Norms.Operator

namespace NonclockCovariance

abbrev Nucleotide := ZMod 2 × ZMod 2

structure LeafPair (n : ℕ) where
  left : Fin n
  right : Fin n
  distinct : left ≠ right

structure Segment (n : ℕ) where
  descendants : Finset (Fin n)
  duration : ℝ
  decay : ℝ
  duration_nonneg : 0 ≤ duration
  decay_nonneg : 0 ≤ decay

abbrev Genealogy (n : ℕ) := List (Segment n)
abbrev Mark (n : ℕ) := Fin n → Nucleotide

noncomputable def pairMark {n : ℕ} (p : LeafPair n) (g : Nucleotide) : Mark n :=
  fun i => if i = p.left ∨ i = p.right then g else 0

noncomputable def contributes {n : ℕ} (segment : Segment n) (mark : Mark n) : ℝ :=
  if (∑ i ∈ segment.descendants, mark i) = 0 then 0 else segment.duration * segment.decay

noncomputable def attenuation {n : ℕ} (g : Genealogy n) (marks : List (Mark n)) : ℝ :=
  Real.exp (-(g.map fun seg => (marks.map fun mark => contributes seg mark).sum).sum)

def onPath {n : ℕ} (segment : Segment n) (p : LeafPair n) : Prop :=
  (p.left ∈ segment.descendants ∧ p.right ∉ segment.descendants) ∨
  (p.right ∈ segment.descendants ∧ p.left ∉ segment.descendants)

instance {n : ℕ} (segment : Segment n) (p : LeafPair n) :
    Decidable (onPath segment p) := by
  unfold onPath
  infer_instance

noncomputable def length {n : ℕ} (gene : Genealogy n) (p : LeafPair n) : ℝ :=
  (gene.map fun seg => if onPath seg p then seg.duration * seg.decay else 0).sum

noncomputable def overlap {n : ℕ} (gene : Genealogy n) (p q : LeafPair n) : ℝ :=
  (gene.map fun seg =>
    if onPath seg p ∧ onPath seg q then seg.duration * seg.decay else 0).sum

def firstChar : Nucleotide := (1, 0)

def secondChar : Nucleotide := (0, 1)

noncomputable def addMarks {n : ℕ} (u v : Mark n) : Mark n :=
  fun x => u x + v x

noncomputable def conditionalMean {n : ℕ} (gene : Genealogy n) (p : LeafPair n) : ℝ :=
  (3 / 4) * (1 - Real.exp (-length gene p))

noncomputable def covarianceConditional {n : ℕ} (gene : Genealogy n)
    (p q : LeafPair n) : ℝ :=
  (3 / 16) * Real.exp (-length gene p - length gene q) *
    (Real.exp (2 * overlap gene p q) + 2 * Real.exp (overlap gene p q) - 3)

noncomputable def averageProduct
    (m k : ℕ) (meanI meanJ sameSite sameGene : ℝ) : ℝ :=
  (∑ i : Fin m, ∑ j : Fin m, ∑ h : Fin k, ∑ l : Fin k,
    if i = j then if h = l then sameSite else sameGene else meanI * meanJ) /
    ((m : ℝ) * (k : ℝ)) ^ 2

noncomputable def averageCovariance
    (m k : ℕ) (meanI meanJ sameSite sameGene : ℝ) : ℝ :=
  averageProduct m k meanI meanJ sameSite sameGene - meanI * meanJ

noncomputable def jacobian (mean : ℝ) : ℝ :=
  4 / (3 - 4 * mean)

noncomputable def deltaWithinGene {n : ℕ} (gene : Genealogy n) (p q : LeafPair n) : ℝ :=
  jacobian (conditionalMean gene p) * jacobian (conditionalMean gene q) *
    covarianceConditional gene p q

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Epoch (ι : Type) where
  jump : ι → ι → ℝ
  reward : ι → ℝ
  jump_nonneg : ∀ i j, 0 ≤ jump i j
  no_self : ∀ i, jump i i = 0

noncomputable def exitRate (epoch : Epoch ι) (i : ι) : ℝ :=
  ∑ j, epoch.jump i j

noncomputable def Epoch.generator (epoch : Epoch ι) : Matrix ι ι ℝ :=
  fun i j => if i = j then -(exitRate epoch i + epoch.reward i) else epoch.jump i j

noncomputable def epochOperator (epoch : Epoch ι) (t : ℝ) (far : ι → ℝ) : ι → ℝ :=
  (NormedSpace.exp (t • epoch.generator)).mulVec far

noncomputable def ancestralEquation (epoch : Epoch ι) (h : ι → ℝ) (i : ι) : ℝ :=
  (∑ j, epoch.jump i j * h j) / (exitRate epoch i + epoch.reward i)

end NonclockCovariance
