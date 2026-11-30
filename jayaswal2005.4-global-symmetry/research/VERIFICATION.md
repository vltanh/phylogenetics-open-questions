# Verification record

Research date: 2026-11-29. Review was performed by collaborating AI agents (GPT-6 Astra Pro); no human or external reviewer is claimed.

## Executed exact checks

`python checks/verify.py` independently reconstructs the displayed matrices and checks:

- All 576 permutation-pair coefficient triples.
- All 575 nonidentity global comparisons, with numerator gap at least 40 throughout `[0,1]`.
- All 46 one-coordinate comparisons, with numerator gap at least 384 throughout `[0,1]`.
- 2,880 direct matrix-score versus polynomial comparisons.
- 150 rooted optimization instances against exhaustive minimization, totaling 10,784 assignments; this includes arbitrary directed rational tables with negative costs.
- Every generated directed message and backpointer against its local Bellman equation; 1,106 state-pair candidate evaluations in the randomized small-tree checks.
- All 256 leaf-pattern probabilities under the original and consistently relabelled quartet parameters.

The example at `t = 1/2` returns score `3/80000` at every vertex root, identity hidden permutations, and 1,344 directed candidate evaluations. The implementation reports that this positive optimum is not simultaneous exact symmetry.

## Source and package checks

`python checks/static_audit.py` checks literal canonical-definition equality in the independent Mathlib-only Challenge, exact equality of all 19 theorem headers across the library/Challenge/Solution, the absence of source proof holes or custom axioms outside Challenge, exact Comparator target correspondence, dependency pins and validation against the official Palomar v0.4 schema. The offline schema SHA-256 is `69377af4b43a5eadc5525b43567b2ebf78f03864edb77d9b05ed10a9e497201c`.

The paper was built with `pdflatex` and rendered with Poppler. All five pages were visually reviewed; a bibliography-only sixth page was removed by compacting reference spacing. The final build reported no overfull-box or unresolved-reference warnings.

`python checks/package.py --check` reconstructs the complete archive byte for byte, verifies its manifest and checksum, and runs the ZIP integrity check. Python caches and LaTeX auxiliary files are excluded.

## Mathematical source review

Review traced the Bellman lower-bound and attainment inductions to actual finite configurations and energies, checked that the score uses the full double sum throughout, and verified the quartet's strict positivity on the open interval `(0,1)`. The finite inequalities were independently recomputed by another agent. The formal margin criterion explicitly uses the actual joint-matrix marginals and connected propagation from an observed anchor. The leaf-law identity explicitly instantiates the product-form general Markov law and does not stop at a generic summation identity.

The work count is a count of two directed table evaluations per edge. The recursive optimization theorem and arithmetic count are represented in Lean; the concrete Python scheduler and conversion of a graph component to the rooted inductive representation are tested implementation correspondences. They are not claimed to be formally verified programs.

## Not executed

Lean elaboration and compilation, kernel replay, the enforcing executable axiom audit, Comparator, NanoDa, human review and external Palomar submission have **not** been executed. No `lake build` or Lean command was run. Source review and Python computations do not establish kernel certification. These limitations also appear in the paper, metadata and handoff instructions.
