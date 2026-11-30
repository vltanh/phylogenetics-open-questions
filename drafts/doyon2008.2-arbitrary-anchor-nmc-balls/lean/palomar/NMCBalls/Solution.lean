module

public import NMCBalls.Enumeration

@[expose] public section

namespace NMCBallsChallenge

open GDLCount NMCBalls
open GDLCount.Tree

/-- Every coefficient counts exactly the original globally valid maps. -/
theorem histogramAt_coeff (s : SpeciesTree) (t : GDLCount.Tree)
    (b : Assignment s.State t) (c : s.State) (k : ℕ) :
    (histogramAt s t b c).coeff k = (sphere s t b c k).card := by
  exact NMCBalls.histogramAt_coeff s t b c k

/-- The cumulative histogram is the exact arbitrary-anchor ball size. -/
theorem histogram_budget (s : SpeciesTree) (t : GDLCount.Tree)
    (b : Assignment s.State t) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), (histogram s t b).coeff k) =
      (ball s t b K).card := by
  exact NMCBalls.histogram_budget s t b K

/-- The distance is structurally bounded, even for arbitrary assignments. -/
theorem distance_bound (s : SpeciesTree) (t : GDLCount.Tree)
    (b a : Assignment s.State t) :
    nmcDistance s t b a ≤ t.size * Fintype.card s.State := by
  exact NMCBalls.distance_bound s t b a

/-- There are no nonzero coefficients beyond the structural bound. -/
theorem histogram_coeff_eq_zero (s : SpeciesTree) (t : GDLCount.Tree)
    (b : Assignment s.State t) (k : ℕ)
    (hk : t.size * Fintype.card s.State < k) :
    (histogram s t b).coeff k = 0 := by
  exact NMCBalls.histogram_coeff_eq_zero s t b k hk

/-- Every internal sphere map has one productive root production. -/
theorem sphere_iff_unique_production (s : SpeciesTree) (l r : GDLCount.Tree)
    (b a : Assignment s.State (.fork l r)) (c : s.State) (k : ℕ) :
    a ∈ sphere s (.fork l r) b c k ↔
      ∃! p : Choice s k,
        p ∈ productions s l r b c k ∧ generates s l r b c k p a := by
  exact NMCBalls.sphere_iff_unique_production s l r b a c k

/-- The explicit recursive grammar emits each sphere map exactly once. -/
theorem sphere_iff_unique_trace (s : SpeciesTree) (t : GDLCount.Tree)
    (b a : Assignment s.State t) (c : s.State) (k : ℕ) :
    a ∈ sphere s t b c k ↔
      ∃! tr : Trace s t k,
        validTrace s t b c k tr ∧ decode s t c k tr = a := by
  exact NMCBalls.sphere_iff_unique_trace s t b a c k

/-- The explicit recursive grammar emits exactly the ball, without duplicates. -/
theorem ball_iff_unique_trace (s : SpeciesTree) (t : GDLCount.Tree)
    (b a : Assignment s.State t) (K : ℕ) :
    a ∈ ball s t b K ↔
      ∃! tr : BallTrace s t K,
        validBallTrace s t b K tr ∧ decodeBall s t b K tr = a := by
  exact NMCBalls.ball_iff_unique_trace s t b a K

/-- Positive child coefficients mean productive grammar states. -/
theorem positive_iff_trace (s : SpeciesTree) (t : GDLCount.Tree)
    (b : Assignment s.State t) (c : s.State) (k : ℕ) :
    0 < (histogramAt s t b c).coeff k ↔
      ∃ tr : Trace s t k, validTrace s t b c k tr := by
  exact NMCBalls.positive_iff_trace s t b c k

end NMCBallsChallenge
