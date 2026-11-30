#!/usr/bin/env python3
"""Create/check Palomar wrappers sharing the pure definition modules."""
from pathlib import Path
import argparse

root = Path(__file__).resolve().parents[1]
statements = '''namespace NMCBallsChallenge

open GDLCount NMCBalls
open GDLCount.Tree

/-- Every coefficient counts exactly the original globally valid maps. -/
theorem histogramAt_coeff (s : SpeciesTree) (t : GDLCount.Tree)
    (b : Assignment s.State t) (c : s.State) (k : ℕ) :
    (histogramAt s t b c).coeff k = (sphere s t b c k).card := by
  sorry

/-- The cumulative histogram is the exact arbitrary-anchor ball size. -/
theorem histogram_budget (s : SpeciesTree) (t : GDLCount.Tree)
    (b : Assignment s.State t) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), (histogram s t b).coeff k) =
      (ball s t b K).card := by
  sorry

/-- The distance is structurally bounded, even for arbitrary assignments. -/
theorem distance_bound (s : SpeciesTree) (t : GDLCount.Tree)
    (b a : Assignment s.State t) :
    nmcDistance s t b a ≤ t.size * Fintype.card s.State := by
  sorry

/-- There are no nonzero coefficients beyond the structural bound. -/
theorem histogram_coeff_eq_zero (s : SpeciesTree) (t : GDLCount.Tree)
    (b : Assignment s.State t) (k : ℕ)
    (hk : t.size * Fintype.card s.State < k) :
    (histogram s t b).coeff k = 0 := by
  sorry

/-- Every internal sphere map has one productive root production. -/
theorem sphere_iff_unique_production (s : SpeciesTree) (l r : GDLCount.Tree)
    (b a : Assignment s.State (.fork l r)) (c : s.State) (k : ℕ) :
    a ∈ sphere s (.fork l r) b c k ↔
      ∃! p : Choice s k,
        p ∈ productions s l r b c k ∧ generates s l r b c k p a := by
  sorry

/-- The explicit recursive grammar emits each sphere map exactly once. -/
theorem sphere_iff_unique_trace (s : SpeciesTree) (t : GDLCount.Tree)
    (b a : Assignment s.State t) (c : s.State) (k : ℕ) :
    a ∈ sphere s t b c k ↔
      ∃! tr : Trace s t k,
        validTrace s t b c k tr ∧ decode s t c k tr = a := by
  sorry

/-- The explicit recursive grammar emits exactly the ball, without duplicates. -/
theorem ball_iff_unique_trace (s : SpeciesTree) (t : GDLCount.Tree)
    (b a : Assignment s.State t) (K : ℕ) :
    a ∈ ball s t b K ↔
      ∃! tr : BallTrace s t K,
        validBallTrace s t b K tr ∧ decodeBall s t b K tr = a := by
  sorry

/-- Positive child coefficients mean productive grammar states. -/
theorem positive_iff_trace (s : SpeciesTree) (t : GDLCount.Tree)
    (b : Assignment s.State t) (c : s.State) (k : ℕ) :
    0 < (histogramAt s t b c).coeff k ↔
      ∃ tr : Trace s t k, validTrace s t b c k tr := by
  sorry

end NMCBallsChallenge
'''
proofs = [
    'NMCBalls.histogramAt_coeff s t b c k',
    'NMCBalls.histogram_budget s t b K',
    'NMCBalls.distance_bound s t b a',
    'NMCBalls.histogram_coeff_eq_zero s t b k hk',
    'NMCBalls.sphere_iff_unique_production s l r b a c k',
    'NMCBalls.sphere_iff_unique_trace s t b a c k',
    'NMCBalls.ball_iff_unique_trace s t b a K',
    'NMCBalls.positive_iff_trace s t b c k',
]
challenge = ('module\n\npublic import NMCBalls.EnumerationDefs\n\n'
             '@[expose] public section\n\n' + statements)
solution = statements
for proof in proofs:
    solution = solution.replace('  sorry', '  exact ' + proof, 1)
solution = ('module\n\npublic import NMCBalls.Enumeration\n\n'
            '@[expose] public section\n\n' + solution)
parser = argparse.ArgumentParser()
parser.add_argument('--check', action='store_true')
args = parser.parse_args()
for name, text in [('Challenge', challenge), ('Solution', solution)]:
    path = root / 'palomar' / 'NMCBalls' / (name + '.lean')
    if args.check:
        if path.read_text() != text:
            raise SystemExit(name + ' is out of sync with the actual definitions/statements')
    else:
        path.write_text(text)
if args.check:
    print('Challenge and Solution share pure definitions and match the source statements')
