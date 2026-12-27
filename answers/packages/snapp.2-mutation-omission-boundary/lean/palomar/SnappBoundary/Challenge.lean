module
public import Mathlib

@[expose] public noncomputable section

namespace SnappBoundaryChallenge

/-- The four complement pairs are 000/111, 001/110, 010/101, 011/100.
Each value is the probability of ONE pattern in that pair. -/
abbrev Triple := Fin 4 → ℝ

def TripleNormalized (p : Triple) : Prop :=
  2 * (p 0 + p 1 + p 2 + p 3) = 1

def d12 (p : Triple) : ℝ := 2 * (p 2 + p 3)
def d13 (p : Triple) : ℝ := 2 * (p 1 + p 3)
def d23 (p : Triple) : ℝ := 2 * (p 1 + p 2)

def tripleLaw (a b c : ℝ) : Triple :=
  ![(2 - a - b - c) / 4, (b + c - a) / 4,
    (a + c - b) / 4, (a + b - c) / 4]

/-- Coalescent no-branch-mutation survival on an edge with endpoint
mismatch levels `parent` and `child`. -/
def edgeSurvival (parent child : ℝ) : ℝ := child / parent

def ratioProduct (a : ℝ) : List ℝ → ℝ
  | [] => 1
  | b :: bs => (b / a) * ratioProduct b bs

def pathEnd (a : ℝ) : List ℝ → ℝ
  | [] => a
  | b :: bs => pathEnd b bs

/-- Symmetric Beta(a,a) root shape producing mismatch h. -/
def betaShape (h : ℝ) : ℝ := h / (1 - 2 * h)

/-- Root spin variance r, squared mutation attenuation t. -/
def pairMoment (r t : ℝ) : ℝ := t * r

def fourthMoment (r t : ℝ) : ℝ := 3 * t ^ 2 * r ^ 2 / (1 + 2 * r)

/-- Probability of one specified singleton or tripleton pattern. -/
def singletonMass (r t : ℝ) : ℝ := (1 - fourthMoment r t) / 16

/-- Probability of one specified doubleton pattern. -/
def doubletonMass (r t : ℝ) : ℝ :=
  (1 - 2 * pairMoment r t + fourthMoment r t) / 16

def constantMass (r t : ℝ) : ℝ :=
  (1 + 6 * pairMoment r t + fourthMoment r t) / 16

def quartetRatio (r t : ℝ) : ℝ := doubletonMass r t / singletonMass r t

/-- The sign deciding representability after polymorphic ascertainment. -/
def obstruction (r t : ℝ) : ℝ :=
  (1 + 2 * r) * (1 - 4 * t * r) + 9 * t ^ 2 * r ^ 2

/-- Doubleton/singleton ratio of the proper mutation-free star, 0<s<1. -/
def neutralRatio (s : ℝ) : ℝ := (1 + s) / (1 + 3 * s)

def fittedVariance (R : ℝ) : ℝ := (1 - R) / (3 * R - 1)

def separatingAttenuation (r : ℝ) : ℝ := 2 * (1 + 2 * r) / (9 * r)

end SnappBoundaryChallenge

namespace SnappBoundaryChallenge

theorem triple_reconstruction (p : Triple) (hp : TripleNormalized p) :
    p = tripleLaw (d12 p) (d13 p) (d23 p) := by
  sorry

theorem triples_equal_of_pairs (p q : Triple)
    (hp : TripleNormalized p) (hq : TripleNormalized q)
    (h12 : d12 p = d12 q) (h13 : d13 p = d13 q) (h23 : d23 p = d23 q) :
    p = q := by
  sorry

theorem mixture_mismatch_monotone (a b s : ℝ)
    (hab : a ≤ b) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) * a + s * b ≤ b := by
  sorry

theorem survival_fit (a b : ℝ) (hb : 0 < b) (hba : b ≤ a) :
    0 < edgeSurvival a b ∧ edgeSurvival a b ≤ 1 ∧
      a * edgeSurvival a b = b := by
  sorry

theorem path_fit (a : ℝ) (xs : List ℝ) (ha : a ≠ 0)
    (hxs : ∀ x ∈ xs, x ≠ 0) :
    a * ratioProduct a xs = pathEnd a xs := by
  sorry

theorem equal_pairs_collapse_edge (a b Z : ℝ) (ha : 0 < a) (hZ : 0 < Z)
    (he : b / Z = a / Z) : b = a ∧ edgeSurvival a b = 1 := by
  sorry

theorem beta_root_fit (h : ℝ) (h0 : 0 < h) (h1 : h < 1 / 2) :
    0 < betaShape h ∧ betaShape h / (2 * betaShape h + 1) = h := by
  sorry

theorem quartet_normalized (r t : ℝ) :
    2 * constantMass r t + 8 * singletonMass r t +
      6 * doubletonMass r t = 1 := by
  sorry

theorem neutral_quartet_inequality (r : ℝ) (hr : 0 < r) :
    2 * doubletonMass r 1 - singletonMass r 1 =
      (1 - r) ^ 2 / (16 * (1 + 2 * r)) ∧
    singletonMass r 1 ≤ 2 * doubletonMass r 1 := by
  sorry

theorem obstruction_identity (r t : ℝ) (hr : 0 < r) :
    2 * doubletonMass r t - singletonMass r t =
      obstruction r t / (16 * (1 + 2 * r)) := by
  sorry

theorem obstruction_completed_square (r t : ℝ) :
    9 * obstruction r t = (9 * r * t - 2 * (1 + 2 * r)) ^ 2 +
      (1 + 2 * r) * (5 - 8 * r) := by
  sorry

theorem sharp_threshold (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    (∃ t : ℝ, 0 < t ∧ t < 1 ∧ obstruction r t < 0) ↔ 5 / 8 < r := by
  sorry

theorem neutral_ratio_range (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    1 / 2 < neutralRatio s ∧ neutralRatio s < 1 := by
  sorry

theorem neutral_ratio_inverse (R : ℝ) (h0 : 1 / 2 < R) (h1 : R < 1) :
    0 < fittedVariance R ∧ fittedVariance R < 1 ∧
      neutralRatio (fittedVariance R) = R := by
  sorry

theorem neutral_ratio_unique (s R : ℝ) (hs : 0 < s)
    (hR : 1 / 2 < R) (h : neutralRatio s = R) :
    s = fittedVariance R := by
  sorry

theorem neutral_ratio_boundary_gap (s : ℝ) (hs : 0 < s) :
    neutralRatio s - 1 / 2 = (1 - s) / (2 * (1 + 3 * s)) := by
  sorry

theorem neutral_ratio_approaches_boundary (eps : ℝ) (heps : 0 < eps) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      0 < neutralRatio s - 1 / 2 ∧ neutralRatio s - 1 / 2 < eps := by
  sorry

theorem neutral_ratio_separated_below (s R : ℝ)
    (hs0 : 0 < s) (hs1 : s < 1) (hR : R < 1 / 2) :
    0 < 1 / 2 - R ∧ 1 / 2 - R < neutralRatio s - R := by
  sorry

theorem fourth_moment_gap (r t : ℝ) (hr0 : 0 < r) (ht0 : 0 < t)
    (ht1 : t < 1) :
    fourthMoment (pairMoment r t) 1 - fourthMoment r t =
      6 * t ^ 2 * r ^ 3 * (1 - t) /
        ((1 + 2 * t * r) * (1 + 2 * r)) ∧
    fourthMoment r t < fourthMoment (pairMoment r t) 1 := by
  sorry

theorem star_mass_bounds (r t : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (ht0 : 0 < t) (ht1 : t < 1) :
    0 < doubletonMass r t ∧ doubletonMass r t < singletonMass r t := by
  sorry

theorem ascertained_fit_iff (r t : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (ht0 : 0 < t) (ht1 : t < 1) :
    (∃ s : ℝ, 0 < s ∧ s < 1 ∧ neutralRatio s = quartetRatio r t) ↔
      0 < obstruction r t := by
  sorry

theorem rational_witness :
    singletonMass (3 / 4) (3 / 4) = 397 / 10240 ∧
    doubletonMass (3 / 4) (3 / 4) = 163 / 10240 ∧
    singletonMass (3 / 4) (3 / 4) -
      2 * doubletonMass (3 / 4) (3 / 4) = 71 / 10240 := by
  sorry

theorem ascertainment_preserves_sign (p1 p2 Z : ℝ) (hZ : 0 < Z) :
    (p1 / Z ≤ 2 * (p2 / Z)) ↔ p1 ≤ 2 * p2 := by
  sorry

end SnappBoundaryChallenge
