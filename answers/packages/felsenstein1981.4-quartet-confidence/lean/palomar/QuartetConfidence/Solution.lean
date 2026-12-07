module

public import QuartetConfidence.Calibration

public section

open scoped BigOperators
open QuartetConfidence

namespace QuartetConfidenceChallenge

variable {S : Type} [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
theorem bound_le_quarter (π : S → ℝ) (hn : ∀ i, 0 ≤ π i)
    (hs : ∑ i, π i = 1) : bound π ≤ 1/4 := by
  exact QuartetConfidence.bound_le_quarter π hn hs

theorem singleton_wrong_le_bound (π : S → ℝ) (hn : ∀ i, 0 ≤ π i)
    (hs : ∑ i, π i = 1) : 2 * pairMass π ≤ bound π := by
  exact QuartetConfidence.singleton_wrong_le_bound π hn hs

theorem binary_uniform_bound : bound (fun _ : Fin 2 => (1/2 : ℝ)) = 1/4 := by
  exact QuartetConfidence.binary_uniform_bound

theorem four_state_uniform_bound : bound (fun _ : Fin 4 => (1/4 : ℝ)) = 3/16 := by
  exact QuartetConfidence.four_state_uniform_bound

theorem compatible_wrong_pairs {c : Cuts} :
    (firstCompatible c = true → !(sameBlock c 0 2 && sameBlock c 1 3) = true) ∧
    (secondCompatible c = true → !(sameBlock c 0 3 && sameBlock c 1 2) = true) := by
  exact QuartetConfidence.compatible_wrong_pairs (c := c)

theorem cut_classification (c : Cuts) :
    (threeBlockCount c, fourBlockCount c) = (0, 0) ∨
    (threeBlockCount c, fourBlockCount c) = (1, 0) ∨
    (threeBlockCount c, fourBlockCount c) = (0, 2) := by
  exact QuartetConfidence.cut_classification c

theorem conditional_wrong_le {S : Type} [Fintype S] [DecidableEq S]
    (π : S → ℝ) (hn : ∀ i, 0 ≤ π i) (hs : ∑ i, π i = 1) (c : Cuts) :
    conditionalWrong π c ≤ bound π := by
  exact QuartetConfidence.conditional_wrong_le π hn hs c

theorem boundary_wrong_mass {S : Type} [Fintype S] [DecidableEq S] (π : S → ℝ) :
    conditionalWrong π boundaryCuts = bound π := by
  exact QuartetConfidence.boundary_wrong_mass π

theorem site_wrong_le {S : Type} [Fintype S] [DecidableEq S]
    (π : S → ℝ) (hn : ∀ i, 0 ≤ π i) (hs : ∑ i, π i = 1)
    (w : Cuts → ℝ) (hw : ∀ c, 0 ≤ w c) (total : ∑ c, w c = 1) :
    (∑ c, w c * conditionalWrong π c) ≤ bound π := by
  exact QuartetConfidence.site_wrong_le π hn hs w hw total

theorem bernoulli_tail_dominated (ps : List ℝ) (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ b) (k : ℕ) :
    tail ps k ≤ tail (List.replicate ps.length b) k := by
  exact QuartetConfidence.bernoulli_tail_dominated ps b hb0 hb1 hp k

theorem exclusion_requires_wrong_support (truth first second h : ℕ)
    (gap : h ≤ max first second - truth) : h ≤ first + second := by
  exact QuartetConfidence.exclusion_requires_wrong_support truth first second h gap

theorem wrong_winner_requires_wrong_support (truth first second h : ℕ)
    (gap : h ≤ first - max truth second ∨ h ≤ second - max truth first) :
    h ≤ first + second := by
  exact QuartetConfidence.wrong_winner_requires_wrong_support truth first second h gap

theorem independent_site_calibration {S : Type} [Fintype S] [DecidableEq S]
    (π : S → ℝ) (hn : ∀ i, 0 ≤ π i) (hs : ∑ i, π i = 1)
    (sites : List (Cuts → ℝ))
    (laws : ∀ w ∈ sites, (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1) (h : ℕ) :
    tail (sites.map (siteWrong π)) h ≤ tail (List.replicate sites.length (bound π)) h := by
  exact QuartetConfidence.independent_site_calibration π hn hs sites laws h

end QuartetConfidenceChallenge
