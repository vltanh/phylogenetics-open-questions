module
public import Mathlib.Tactic
@[expose] public section
-- BEGIN SHARED DEFINITIONS
namespace PaddedQuartets

/-- On sorted original labels a,b,c the selected close pair is ab, ac or bc. -/
inductive TripResolution | ab | ac | bc deriving DecidableEq

/-- On sorted a,b,c and one outside label y these mean ab|cy, ac|by, ay|bc. -/
inductive QuartetResolution | ab_cy | ac_by | ay_bc deriving DecidableEq

def withOutgroup : TripResolution → QuartetResolution
  | .ab => .ab_cy
  | .ac => .ac_by
  | .bc => .ay_bc

/-- Rooted error counts for the restrictions obtained at the different
    padding leaves. The common pure-original score and all remaining errors
    are recorded separately. -/
structure Counts where
  pureOriginal : ℕ
  sections : List ℕ
  scaffold : ℕ

def fullCost (c : Counts) : ℕ := c.pureOriginal+c.sections.sum+c.scaffold

def graftCost (copies rooted core : ℕ) : ℕ := copies*rooted+core

end PaddedQuartets
-- END SHARED DEFINITIONS

namespace PaddedQuartetsChallenge
open PaddedQuartets

/-- Section 2 (outgroup equivalence). -/
theorem outgroup_error (observed actual : TripResolution) :
    (withOutgroup observed ≠ withOutgroup actual) ↔ observed ≠ actual := by
  sorry

/-- Lemma 2 (minimum section sum). -/
theorem section_sum (scores : List ℕ) (a : ℕ) (low : ∀ c ∈ scores, a ≤ c) :
    scores.length*a ≤ scores.sum := by
  sorry

/-- Lemma 2 (equality of sections). -/
theorem sections_equal (scores : List ℕ) (a : ℕ) (low : ∀ c ∈ scores, a ≤ c)
    (eq : scores.sum = scores.length*a) : ∀ c ∈ scores, c = a := by
  sorry

/-- Lemma 2 (regraft score comparison). -/
theorem regraft (c : Counts) (a : ℕ) (low : ∀ x ∈ c.sections, a ≤ x) :
    graftCost c.sections.length a c.pureOriginal ≤ fullCost c := by
  sorry

/-- Lemma 2 (equality conditions). -/
theorem optimum_scaffold (c : Counts) (a : ℕ) (low : ∀ x ∈ c.sections, a ≤ x)
    (optimal : fullCost c ≤ graftCost c.sections.length a c.pureOriginal) :
    c.scaffold = 0 ∧ ∀ x ∈ c.sections, x = a := by
  sorry

/-- Corollary 3 (lexicographic separation). -/
theorem lexicographic (r b p q core other : ℕ) (hr : b < r) (hc : core ≤ b)
    (hq : p < q) : graftCost r p core < graftCost r q other := by
  sorry

/-- Corollary 3 (quotient decoding). -/
theorem decode (r b p k : ℕ) (hr : b < r) (low : r*p ≤ k) (high : k ≤ r*p+b) :
    k/r = p := by
  sorry

/-- Theorem 1 (threshold transfer). -/
theorem decision (r b p k t : ℕ) (hr : b < r)
    (low : r*p ≤ k) (high : k ≤ r*p+b) :
    k ≤ r*t+b ↔ p ≤ t := by
  sorry

/-- Corollary 4 (one-sided decoding). -/
theorem feasible_additive (r b p optimum returned err : ℕ) (slack : b+err < r)
    (low : r*p ≤ optimum) (high : optimum ≤ r*p+b)
    (feasible : optimum ≤ returned) (guarantee : returned ≤ optimum+err) :
    returned/r = p := by
  sorry

/-- Corollary 4 (two-sided intervals). -/
theorem estimate_gap (r b a : ℝ) (gap : b+2*a < r) (p : ℕ) :
    r*(p:ℝ)+b+a < r*((p:ℝ)+1)-a := by
  sorry

/-- Theorem 1 (supplied witness bound). -/
theorem witness_budget (r p b m : ℕ) (hb : b ≤ r) (hp : p+1 ≤ m^3) :
    graftCost r p b ≤ r*m^3 := by
  sorry

end PaddedQuartetsChallenge
