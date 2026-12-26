module
public import Mathlib

@[expose] public section
noncomputable section
open scoped BigOperators

-- BEGIN SHARED DEFINITIONS
namespace LSHDependence

/-- CFN transition probability. -/
def transition (p : ℝ) (x y : Bool) : ℝ := if x = y then 1 - p else p

/-- Likelihood message through one edge from an arbitrary finite descendant subtree. -/
def message (p : ℝ) (H : Bool → ℝ) (x : Bool) : ℝ :=
  ∑ y : Bool, transition p x y * H y

/-- Marginal root likelihood at a cherry with an arbitrary third component. -/
def rootLike (pa pb pc : ℝ) (a b : Bool) (H : Bool → ℝ) (x : Bool) : ℝ :=
  transition pa x a * transition pb x b * message pc H x

/-- Bernoulli atom weight: `true` records an edge flip. -/
def bitMass (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- Sign associated with a Boolean state or flip. -/
def spin (b : Bool) : ℝ := if b then -1 else 1

/-- Uniform root and independent flips on u--r, r--a, u--b, r--q. -/
abbrev Outcome := Bool × Bool × Bool × Bool × Bool

/-- Joint atom weight for the uniform root and four independent edge flips. -/
def mass (p1 p2 pb pq : ℝ) (z : Outcome) : ℝ :=
  (1/2 : ℝ) * bitMass p1 z.2.1 * bitMass p2 z.2.2.1 *
    bitMass pb z.2.2.2.1 * bitMass pq z.2.2.2.2

/-- Leaf `a`: root sign times the `u--r` and `r--a` flip signs. -/
def stateA (z : Outcome) : ℝ := spin z.1 * spin z.2.1 * spin z.2.2.1

/-- Leaf `b`: root sign times the `u--b` flip sign. -/
def stateB (z : Outcome) : ℝ := spin z.1 * spin z.2.2.2.1

/-- Query `q`: root sign times the `u--r` and `r--q` flip signs. -/
def stateQ (z : Outcome) : ℝ := spin z.1 * spin z.2.1 * spin z.2.2.2.2

/-- Expectation by summing the explicit 32-outcome atom weights. -/
def expectation (p1 p2 pb pq : ℝ) (f : Outcome → ℝ) : ℝ :=
  ∑ z : Outcome, mass p1 p2 pb pq z * f z

/-- CFN correlation along a path of evolutionary length `d`. -/
def decay (d : ℝ) : ℝ := Real.exp (-2 * d)

/-- CFN flip probability associated with an evolutionary length. -/
def flipProb (d : ℝ) : ℝ := (1 - decay d) / 2

/-- CFN correlation-to-distance transform; statistical use requires positive correlation. -/
def corrDistance (c : ℝ) : ℝ := -(1 / 2 : ℝ) * Real.log c

/-- Published three-distance edge score. -/
def oldScore (dAq dBq dAB : ℝ) : ℝ := (dAq + dBq - dAB) / 2

variable {ι : Type*} [Fintype ι]

/-- Nonnegative finite anchor weights with at least one strictly positive weight. -/
def GoodWeights (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∃ i, 0 < w i

/-- Unnormalized weighted sum of the CFN correlations at the supplied distances. -/
def weightedCorr (w d : ι → ℝ) : ℝ := ∑ i, w i * decay (d i)

/-- Query correlation divided by known backbone attenuation, then transformed to distance. -/
def calibrated (w stem observed : ι → ℝ) : ℝ :=
  corrDistance (weightedCorr w observed / weightedCorr w stem)

/-- Attachment location relative to an oriented candidate edge. -/
inductive Region where
  | inside
  | left
  | right
  deriving DecidableEq

/-- Local path geometry. The overlap is the common initial path from an endpoint
    to the attachment and to an anchor. All quantities are in evolutionary-length units. -/
def leftDistances (r : Region) (p h L s : ℝ) (stem overlap : ι → ℝ) : ι → ℝ :=
  match r with
  | .inside => fun i => p + s + stem i
  | .left => fun i => p + h + stem i - 2 * overlap i
  | .right => fun i => p + h + L + stem i

/-- The right-side anchor distances in the same three explicit path-overlap cases. -/
def rightDistances (r : Region) (p h L s : ℝ) (stem overlap : ι → ℝ) : ι → ℝ :=
  match r with
  | .inside => fun i => p + L - s + stem i
  | .left => fun i => p + h + L + stem i
  | .right => fun i => p + h + stem i - 2 * overlap i

/-- Candidate attachment coordinate measured from the left endpoint. -/
def foot (L Du Dv : ℝ) : ℝ := (Du - Dv + L) / 2

/-- Candidate pendant length from the two calibrated endpoint distances. -/
def pendant (L Du Dv : ℝ) : ℝ := (Du + Dv - L) / 2

variable {κ : Type*} [Fintype κ]

/-- Calibrated attachment coordinate after substituting the explicit local distance arrays. -/
def localFoot (r : Region) (p h L s : ℝ)
    (wu da oa : ι → ℝ) (wv db ob : κ → ℝ) : ℝ :=
  foot L (calibrated wu da (leftDistances r p h L s da oa))
    (calibrated wv db (rightDistances r p h L s db ob))

end LSHDependence
-- END SHARED DEFINITIONS
