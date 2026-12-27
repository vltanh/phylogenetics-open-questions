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

namespace LSHDependenceChallenge
open LSHDependence
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem message_bounds (p : ℝ) (hp : p ≤ 1 / 2)
    (H : Bool → ℝ) (hH : ∀ y, 0 ≤ H y) (x : Bool) :
    p * (∑ y : Bool, H y) ≤ message p H x ∧
      message p H x ≤ (1 - p) * (∑ y : Bool, H y) := by
  sorry

theorem dominant_leaf (pa pb pc : ℝ)
    (ha0 : 0 < pa) (ha1 : pa < 1 / 2)
    (hb0 : 0 < pb) (hb1 : pb < 1 / 2)
    (hc0 : 0 < pc) (hc1 : pc < 1 / 2)
    (hdom : pa * (1 - pb) * (1 - pc) < (1 - pa) * pb * pc)
    (H : Bool → ℝ) (hH : ∀ y, 0 ≤ H y) (hs : 0 < ∑ y : Bool, H y)
    (a b : Bool) : rootLike pa pb pc a b H (!a) < rootLike pa pb pc a b H a := by
  sorry

theorem extreme_likelihoods (pa pb pc : ℝ) (a : Bool) :
    rootLike pa pb pc a (!a) (fun y => if y = (!a) then 1 else 0) a =
      (1-pa)*pb*pc ∧
    rootLike pa pb pc a (!a) (fun y => if y = (!a) then 1 else 0) (!a) =
      pa*(1-pb)*(1-pc) := by
  sorry

theorem dominance_iff (pa pb pc : ℝ)
    (ha0 : 0 < pa) (ha1 : pa < 1/2) (hb0 : 0 < pb) (hb1 : pb < 1/2)
    (hc0 : 0 < pc) (hc1 : pc < 1/2) (a : Bool) :
    (∀ (b : Bool) (H : Bool → ℝ), (∀ y, 0 ≤ H y) →
      0 < (∑ y : Bool, H y) →
      rootLike pa pb pc a b H (!a) < rootLike pa pb pc a b H a) ↔
    pa*(1-pb)*(1-pc) < (1-pa)*pb*pc := by
  sorry

theorem mass_total (p1 p2 pb pq : ℝ) : (∑ z : Outcome, mass p1 p2 pb pq z) = 1 := by
  sorry

theorem mass_nonnegative (p1 p2 pb pq : ℝ)
    (h1 : 0 ≤ p1 ∧ p1 ≤ 1) (h2 : 0 ≤ p2 ∧ p2 ≤ 1)
    (hb : 0 ≤ pb ∧ pb ≤ 1) (hq : 0 ≤ pq ∧ pq ≤ 1) (z : Outcome) :
    0 ≤ mass p1 p2 pb pq z := by
  sorry

theorem actual_correlations (p1 p2 pb pq : ℝ) :
    expectation p1 p2 pb pq (fun z => stateA z * stateQ z) = (1 - 2*p2)*(1 - 2*pq) ∧
    expectation p1 p2 pb pq (fun z => stateB z * stateQ z) =
      (1 - 2*pb)*(1 - 2*p1)*(1 - 2*pq) ∧
    expectation p1 p2 pb pq (fun z => stateA z * stateB z) =
      (1 - 2*pb)*(1 - 2*p1)*(1 - 2*p2) := by
  sorry

theorem actual_path_distances (s t b p : ℝ) :
    corrDistance (expectation (flipProb s) (flipProb t) (flipProb b) (flipProb p)
      (fun z => stateA z * stateQ z)) = t + p ∧
    corrDistance (expectation (flipProb s) (flipProb t) (flipProb b) (flipProb p)
      (fun z => stateB z * stateQ z)) = b + s + p ∧
    corrDistance (expectation (flipProb s) (flipProb t) (flipProb b) (flipProb p)
      (fun z => stateA z * stateB z)) = b + s + t := by
  sorry

theorem strict_wrong_edge (s t b p : ℝ) (ht : 0 < t) :
    oldScore (t + p) (b + s + p) (b + s + t) = p ∧
    oldScore (t + p) (t + p) 0 = t + p ∧
    oldScore (t + p) (b + s + p) (b + s + t) < oldScore (t + p) (t + p) 0 := by
  sorry

theorem rational_copying_example :
    (199/20000 : ℝ) * (1 - 1/10) * (1 - 1/10) <
      (1 - 199/20000) * (1/10) * (1/10) ∧
    (1/200 : ℝ) + 1/200 - 2*(1/200)*(1/200) = 199/20000 := by
  sorry

theorem calibrated_shift (w d : ι → ℝ) (hw : GoodWeights w) (t : ℝ) :
    calibrated w d (fun i => t + d i) = t := by
  sorry

theorem calibrated_le (w d observed : ι → ℝ) (hw : GoodWeights w) (t : ℝ)
    (htri : ∀ i, observed i ≤ t + d i) : calibrated w d observed ≤ t := by
  sorry

theorem inside_exact (p h L s : ℝ) (wu da oa : ι → ℝ) (wv db ob : κ → ℝ)
    (hwu : GoodWeights wu) (hwv : GoodWeights wv) :
    localFoot .inside p h L s wu da oa wv db ob = s ∧
    pendant L (calibrated wu da (leftDistances .inside p h L s da oa))
      (calibrated wv db (rightDistances .inside p h L s db ob)) = p := by
  sorry

theorem left_excluded (p h L s : ℝ) (wu da oa : ι → ℝ) (wv db ob : κ → ℝ)
    (hwu : GoodWeights wu) (hwv : GoodWeights wv) (hoa : ∀ i, 0 ≤ oa i) :
    localFoot .left p h L s wu da oa wv db ob ≤ 0 := by
  sorry

theorem right_excluded (p h L s : ℝ) (wu da oa : ι → ℝ) (wv db ob : κ → ℝ)
    (hwu : GoodWeights wu) (hwv : GoodWeights wv) (hob : ∀ i, 0 ≤ ob i) :
    L ≤ localFoot .right p h L s wu da oa wv db ob := by
  sorry

theorem interior_iff (r : Region) (p h L s : ℝ)
    (wu da oa : ι → ℝ) (wv db ob : κ → ℝ)
    (hwu : GoodWeights wu) (hwv : GoodWeights wv)
    (hoa : ∀ i, 0 ≤ oa i) (hob : ∀ i, 0 ≤ ob i)
    (hs : 0 < s ∧ s < L) :
    (0 < localFoot r p h L s wu da oa wv db ob ∧
      localFoot r p h L s wu da oa wv db ob < L) ↔ r = .inside := by
  sorry

theorem calibrated_interval (α c lo hi : ℝ) (hα : 0 < α) (hlo : 0 < lo)
    (hlc : lo ≤ c) (hch : c ≤ hi) :
    corrDistance (hi/α) ≤ corrDistance (c/α) ∧
      corrDistance (c/α) ≤ corrDistance (lo/α) := by
  sorry

theorem foot_enclosure (L Du Dv ulo uhi vlo vhi : ℝ)
    (hu : ulo ≤ Du ∧ Du ≤ uhi) (hv : vlo ≤ Dv ∧ Dv ≤ vhi) :
    foot L ulo vhi ≤ foot L Du Dv ∧ foot L Du Dv ≤ foot L uhi vlo := by
  sorry

theorem certified_region (r : Region) (p h L s lo hi : ℝ)
    (wu da oa : ι → ℝ) (wv db ob : κ → ℝ)
    (hwu : GoodWeights wu) (hwv : GoodWeights wv)
    (hoa : ∀ i, 0 ≤ oa i) (hob : ∀ i, 0 ≤ ob i)
    (hs : 0 < s ∧ s < L)
    (henc : lo ≤ localFoot r p h L s wu da oa wv db ob ∧
      localFoot r p h L s wu da oa wv db ob ≤ hi)
    (hcert : 0 < lo ∧ hi < L) : r = .inside := by
  sorry

theorem margin_recovery (L x xhat ε : ℝ) (hε : 0 ≤ ε)
    (herr : |xhat-x| ≤ ε) (hmargin : 2*ε < x ∧ x < L-2*ε) :
    ε < xhat ∧ xhat < L-ε := by
  sorry

theorem soft_bounded (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : (∑ i, w i) = 1) (hz : ∀ i, -1 ≤ z i ∧ z i ≤ 1) :
    -1 ≤ (∑ i, w i*z i) ∧ (∑ i, w i*z i) ≤ 1 := by
  sorry

end LSHDependenceChallenge
