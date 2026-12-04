import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace NonclockCovarianceChallenge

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

noncomputable def length {n : ℕ} (gene : Genealogy n) (p : LeafPair n) : ℝ := by
  classical
  exact (gene.map fun seg => if onPath seg p then seg.duration * seg.decay else 0).sum

noncomputable def overlap {n : ℕ} (gene : Genealogy n) (p q : LeafPair n) : ℝ := by
  classical
  exact (gene.map fun seg =>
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


/-- Equation (2) for a single pair of nonzero equal marks. -/
theorem single_pair_attenuation {n : ℕ} (gene : Genealogy n) (p : LeafPair n)
    (mark : Nucleotide) (hne : mark ≠ 0) :
    attenuation gene [pairMark p mark] = Real.exp (-length gene p) := by
  sorry

/-- The three joint JC rewards before integrating over the genealogy. -/
theorem joint_attenuations {n : ℕ} (gene : Genealogy n) (p q : LeafPair n) :
    let u := pairMark p firstChar
    let v := pairMark q firstChar
    let w := pairMark q secondChar
    attenuation gene [u, v] = Real.exp (-length gene p - length gene q) ∧
    attenuation gene [addMarks u v] =
      Real.exp (-length gene p - length gene q + 2 * overlap gene p q) ∧
    attenuation gene [addMarks u w] =
      Real.exp (-length gene p - length gene q + overlap gene p q) := by
  sorry

/-- The exact covariance of equal-sized independent loci with linked sites. -/
theorem locus_covariance (m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (meanI meanJ sameSite sameGene : ℝ) :
    averageCovariance m k meanI meanJ sameSite sameGene =
      (sameGene - meanI * meanJ) / (m : ℝ) +
      (sameSite - sameGene) / ((m : ℝ) * (k : ℝ)) := by
  sorry

/-- The finite-epoch operator satisfies the killed jump-generator ODE. -/
theorem finite_epoch_ode {ι : Type} [Fintype ι] [DecidableEq ι]
    (epoch : Epoch ι) (far : ι → ℝ) (t : ℝ) (i : ι) :
    HasDerivAt (fun s : ℝ => epochOperator epoch s far i)
      ((epoch.generator.mulVec (epochOperator epoch t far)) i) t := by
  sorry

/-- The first exponential waiting time gives the ancestral equation (3). -/
theorem ancestral_waiting_time {ι : Type} [Fintype ι] [DecidableEq ι]
    (epoch : Epoch ι) (h : ι → ℝ) (i : ι)
    (positive : 0 < exitRate epoch i + epoch.reward i) :
    (∫ t : ℝ in Set.Ioi 0,
        Real.exp (-(exitRate epoch i + epoch.reward i) * t) *
        (∑ j, epoch.jump i j * h j)) =
      ancestralEquation epoch h i := by
  sorry

/-- The within-locus conditional delta coefficient in equation (7). -/
theorem within_gene_delta {n : ℕ} (gene : Genealogy n) (p q : LeafPair n) :
    deltaWithinGene gene p q =
      (Real.exp (2 * overlap gene p q) + 2 * Real.exp (overlap gene p q) - 3) / 3 := by
  sorry

/-- The last root waiting time gives the sharp integrability boundary. -/
theorem last_root_wait_integrable (r c : ℝ) (hr : 0 ≤ r) (hc : 0 < c) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ => c * Real.exp ((4 * r - c) * t)) (Set.Ioi 0) ↔ 4 * r < c := by
  sorry

end NonclockCovarianceChallenge
