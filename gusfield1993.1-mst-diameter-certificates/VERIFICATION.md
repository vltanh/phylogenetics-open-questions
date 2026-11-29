# Verification and formal scope

## Status

The paper and proof sources are **agent-reviewed drafts, uncompiled**. Mathematical review covered the constructive traversal and terminal shortcutting argument, extremal stars, noninjective image transport, actual edit-distance realization, and residual-cut strengthening. An independent agent reviewed `Cuts.lean`, `Images.lean`, and `Edits.lean`, including their zero-distance boundaries and the unrestricted ancestral-string domain.

No Lean compilation, kernel verification, transitive axiom audit, Comparator execution, NanoDa execution, or Palomar acceptance is claimed. The project targets Lean and Mathlib `v4.37.0-rc1`. The 27 Challenge theorem placeholders are intentional independent tasks; proof modules and Solution contain no intentional proof holes.

## Executed finite checks

The recorded run of `checks/verify.py` reports:

| Check | Cases |
|---|---:|
| Insertion/deletion string-pair distances | 225 |
| Homopolymer families, including zero radii | 70 |
| Nonnegative complete-graph MST instances | 32 |
| Spanning trees enumerated to check those MST values | 1,160 |
| Weighted-tree cut decompositions | 54 |
| Certificate with a nonmetric residual | 1 |
| Numerical LP proposal rechecked rationally | 1 |
| Invalid inputs rejected | 2 |
| All-zero ratio boundary | 1 |

`checks/results.json` records the counts and the rectangle example. The rectangle has `M=7`, `D=5`, base bound `6`, and cut bound `7`. The optional LP run took two constraint-generation iterations; this is an observed finite run, not a complexity or optimality guarantee.

Rational arithmetic checks the metric law, nonnegative cut weights, domination of cut distances by the original matrix, residual MST and maximum entry, and the resulting certificate. The finite tests do not prove the infinite statements or verify Lean elaboration.

## What the Lean statements express

The library uses a singleton/graft datatype for finite labelled trees. Grafting joins two vertex-disjoint copies, so repeated labels are allowed. Terminal MST values minimize over all such trees with exactly the terminal label set; evolutionary-tree lower bounds quantify over all such trees containing that set in the ambient label space.

The proof constructs the covering walk rather than assuming one. It shortcuts using the original metric, derives the MST and diameter bound, proves the star family's values against every permitted topology, and proves invariance of MST values under isometries that can identify zero-distance labels.

The edit model permits insertion or deletion anywhere in a string and defines distance by the least script length. The homopolymer lower bound follows from a signed-count invariant of actual scripts. The string optimum ranges over **all ancestral strings** in the alphabet, not just the displayed star labels.

For cuts, domination is required only on terminal pairs. The residual matrix is nonnegative there but need not be metric. A terminal-only covering walk has residual cost at least the residual MST; its cut crossings give the remaining lower bound. No residual triangle inequality or residual shortcutting assumption is used.

The exact mathematical targets and their paper locations are listed in [PAPER_TO_LEAN.md](PAPER_TO_LEAN.md) and the machine-readable target list.

## Deliberate boundaries

- The correspondence between singleton/graft trees and ordinary graph spanning trees is proved in paper prose. A second graph datatype and the correctness of Prim's implementation are not formalized.
- The LP separation argument uses standard optimization theory in the paper. Its polynomial-time consequence and the Python constraint-generation routine are not Lean targets.
- Optional floating-point optimization proposes weights only. Rational feasibility repair and recomputation protect certificate validity; solver optimality is not asserted.
- The sharp abstract family is a pseudometric family. Its string realizations use a growing alphabet and unit insertion/deletion costs; zero radii may identify observed strings.
- An exact cut decomposition gives a lower bound in any compatible ambient metric. Equality with the actual ancestral-string optimum additionally needs a realizing string-labelled tree. The Lean statement includes that witness.
- Ratios require positive denominators. The zero optimum remains covered by the lower-bound and exactness statements.

No executable formal checker has accepted this package yet. Source consistency and finite experiments are evidence for a draft, not substitutes for that future check.
