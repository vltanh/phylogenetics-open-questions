module
public import PaddedQuartets.Results
public section
namespace PaddedQuartetsChallenge
open PaddedQuartets

/-- Section 2 (outgroup equivalence). -/
theorem outgroup_error (observed actual : TripResolution) :
    (withOutgroup observed ≠ withOutgroup actual) ↔ observed ≠ actual := by
  exact PaddedQuartets.outgroup_error observed actual

/-- Lemma 2 (minimum section sum). -/
theorem section_sum (scores : List ℕ) (a : ℕ) (low : ∀ c ∈ scores, a ≤ c) :
    scores.length*a ≤ scores.sum := by
  exact PaddedQuartets.section_sum scores a low

/-- Lemma 2 (equality of sections). -/
theorem sections_equal (scores : List ℕ) (a : ℕ) (low : ∀ c ∈ scores, a ≤ c)
    (eq : scores.sum = scores.length*a) : ∀ c ∈ scores, c = a := by
  exact PaddedQuartets.sections_equal scores a low eq

/-- Lemma 2 (regraft score comparison). -/
theorem regraft (c : Counts) (a : ℕ) (low : ∀ x ∈ c.sections, a ≤ x) :
    graftCost c.sections.length a c.pureOriginal ≤ fullCost c := by
  exact PaddedQuartets.regraft c a low

/-- Lemma 2 (equality conditions). -/
theorem optimum_scaffold (c : Counts) (a : ℕ) (low : ∀ x ∈ c.sections, a ≤ x)
    (optimal : fullCost c ≤ graftCost c.sections.length a c.pureOriginal) :
    c.scaffold = 0 ∧ ∀ x ∈ c.sections, x = a := by
  exact PaddedQuartets.optimum_scaffold c a low optimal

/-- Corollary 3 (lexicographic separation). -/
theorem lexicographic (r b p q core other : ℕ) (hr : b < r) (hc : core ≤ b)
    (hq : p < q) : graftCost r p core < graftCost r q other := by
  exact PaddedQuartets.lexicographic r b p q core other hr hc hq

/-- Corollary 3 (quotient decoding). -/
theorem decode (r b p k : ℕ) (hr : b < r) (low : r*p ≤ k) (high : k ≤ r*p+b) :
    k/r = p := by
  exact PaddedQuartets.decode r b p k hr low high

/-- Theorem 1 (threshold transfer). -/
theorem decision (r b p k t : ℕ) (hr : b < r)
    (low : r*p ≤ k) (high : k ≤ r*p+b) :
    k ≤ r*t+b ↔ p ≤ t := by
  exact PaddedQuartets.decision r b p k t hr low high

/-- Corollary 4 (one-sided decoding). -/
theorem feasible_additive (r b p optimum returned err : ℕ) (slack : b+err < r)
    (low : r*p ≤ optimum) (high : optimum ≤ r*p+b)
    (feasible : optimum ≤ returned) (guarantee : returned ≤ optimum+err) :
    returned/r = p := by
  exact PaddedQuartets.feasible_additive r b p optimum returned err slack low high feasible guarantee

/-- Corollary 4 (two-sided intervals). -/
theorem estimate_gap (r b a : ℝ) (gap : b+2*a < r) (p : ℕ) :
    r*(p:ℝ)+b+a < r*((p:ℝ)+1)-a := by
  exact PaddedQuartets.estimate_gap r b a gap p

/-- Theorem 1 (supplied witness bound). -/
theorem witness_budget (r p b m : ℕ) (hb : b ≤ r) (hp : p+1 ≤ m^3) :
    graftCost r p b ≤ r*m^3 := by
  exact PaddedQuartets.witness_budget r p b m hb hp

end PaddedQuartetsChallenge
