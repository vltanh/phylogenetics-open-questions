# Review and verification boundary

## Mathematical and source review

An independent root agent checked the literal five-case window decomposition, all four occurrence/gap formulas under greedy non-overlapping matching, the fixed-separator fibre equivalence, and the arbitrary-`K` family. It strengthened the construction to a same-coordinate single crossover and checked the two differing nucleotide positions. It also verified the author's code convention independently.

The review required the histograms to follow from literal substring matching, rather than introducing the desired formulas as assumptions. The source now follows that chain through `Windows`, `Occurrences`, `Greedy`, `Histograms`, `Fibre`, and `Witness`. No theorem assumes its own histogram correspondence.

The general characterization fixes the separator length. The three-bag statement covers empty lists; the prose interpretation as first/last run lengths is restricted to nonempty lists. No factorial fibre-size theorem, generic ancestral-history impossibility, or statistical consistency claim is made.

## Executed checks

- Independent regex evaluation versus run formulas and full fibre predictions.
- Independent full fragment regex recomputation versus suffix/predecessor moment scanning, including greedy phase resets.
- Source copy and target-signature synchronization for 22 independent Palomar targets.
- Official v0.4 metadata schema validation.
- Manuscript PDF rendering and visual inspection.
- Deterministic archive contents, source hashes and archive checksum verification.

The exact finite counts are in `checks/verification.json`. The packaging receipt is in `checks/package-verification.json` after final packaging.

## Not executed or not established

Lean elaboration/compilation, kernel checking, axiom dependency audits, Comparator, NanoDa, Palomar submission/acceptance, independent human review, exhaustive publication-priority verification, formal refinement of the Python code, machine-cost proofs, statistical false-positive calibration, and biological benchmarks were not performed. The Lean scripts can contain elaboration defects even though their mathematical arguments and declared source correspondence were reviewed.

This is a **Partial** answer to the catalogue question and a **claimed mathematical draft** within its stated hypotheses, not a certified final theorem release.
