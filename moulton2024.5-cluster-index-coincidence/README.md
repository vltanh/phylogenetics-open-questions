# Partial: Fair Proportion / Equal Splits coincidence on cluster systems

Question: **`moulton2024.5`**, Moulton, Spillner and Wicke (2024), Section 8.

**Results:** both universal-weight and fixed-weight characterizations.
For arbitrary overlapping cluster systems, the two indices agree for
**every strictly positive weighting** exactly when each
cluster has uniform fractional coverage by its maximal proper subclusters and
its uncovered taxa. If all singleton clusters are present, the same condition
characterizes equality of rankings for every positive weighting. Failure gives
an explicit positive weighting with a strict pairwise ranking reversal.

For **every cluster system of rank at most three**, on arbitrarily many taxa,
fixed-weight score equality is an explicit weighted balance equation on triples.
A strictly positive coincidence weighting exists exactly when every edge of a
directed support graph has a return path. The result extends to arbitrary-rank
systems whenever each nonzero coefficient discrepancy has one positive
coordinate. The exact solver returns either positive coincidence weights or a
taxon set certifying that no positive weighting can work.

**Why Partial:** higher-rank discrepancies with several positive coordinates need
a broader structural theory, as do further index pairs and split counterparts.
The rank-three fixed-weight subproblem is characterized, including cancellations.
Binary-tree results and standard Markov-chain principles are credited.
Research priority is not certified.

## Read and reproduce

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Source and novelty audit](SOURCE_AUDIT.md), [repository audit](REPOSITORY_AUDIT.md),
  and [verification record](VERIFICATION.md).
- [Exact recognizer](checks/recognize.py), independent [checks](checks/verify.py),
  [positive-weight solver](checks/positive_flow.py), and
  [cancellation example](checks/cancellation.json).
- [Lean definitions](lean/ClusterCoincidence/Defs.lean),
  [proofs](lean/ClusterCoincidence/Main.lean), and
  [finite certificate](lean/ClusterCoincidence/Examples.lean).
- [Flow characterization](lean/ClusterCoincidence/Flow.lean),
  [elementary stationary proof](lean/ClusterCoincidence/Markov.lean),
  [source transport](lean/ClusterCoincidence/Transport.lean), and
  [rank-three proof](lean/ClusterCoincidence/RankThree.lean).
- [Palomar metadata](lean/palomar/ClusterCoincidence/formalization.yaml), independent
  [Challenge](lean/palomar/ClusterCoincidence/Challenge.lean),
  [Solution](lean/palomar/ClusterCoincidence/Solution.lean), and
  [submission instructions](submission/README.md).
- [Remaining research scope](NEXT_STEPS.md), including the unfinished general
  graph-family extension and its supplementary
  [rank-five example](checks/larger_cancellation.json).

```sh
python checks/verify.py
python checks/recognize.py checks/cancellation.json
python checks/recognize.py checks/larger_cancellation.json
python checks/source_audit.py
python checks/package.py
```

The example reports `input_weight_scores_equal: true` and
`all_positive_weight_scores_equal: false`, then produces exact rational positive
weights that reverse a pair's order. Its `positive_coincidence` result also supplies
positive equal-score weights, while `rank_three_balance` exposes the exact
incoming and outgoing triple sums for the supplied weighting. An uncovered
larger-rank input is reported as outside the sign class, not as impossible.
The program accepts explicitly listed
clusters, not an implicit exponentially large family. Missing singleton clusters
do not affect the score theorem; they disable the universal ranking theorem.

The local test needs only maximal-child membership and cluster cardinalities.
The direct implementation uses a polynomial number of set comparisons and exact
rational operations; the manuscript gives the operation estimate. Executable
refinement and machine-cost bounds are outside the Lean draft.

## Verification status

Exact checks passed on **32,902 exhaustive families**, **400 random families**,
**255,071 recursive rows**, and **2,273 positive ranking witnesses**.
The source recurrence, support, completeness, local characterization and witness
signs were checked with rational arithmetic. The cancellation and input-regression
checks passed.

The strengthened run covered **26,250 one-source families** and independently
validated **3,483 positive coincidence constructions**, **22,767 separating-cut
certificates**, and **16,552 rank-three fixed-weight formulas**. The additional
six-taxon example has rank five and equal scores at the supplied positive weights;
it is supplementary finite evidence outside the numbered Lean theorem set.

**Lean is source-reviewed and uncompiled.** All numbered mathematical claims in
the manuscript have **52 matched proof targets** and **35 copied definitions**.
No intentional admissions, custom
axioms, or `native_decide` occur in the proof library or Solution. Challenge
placeholders are deliberate. Source comparison and schema validation are not
elaboration, kernel verification, the supplied enforcing axiom audit, Comparator,
NanoDa, or Palomar acceptance. Those checks have not been run.

The package follows `fischer2025-perfect.3-fixing-taxon-extremum`, with the same
pinned Lean/Mathlib version. AI-assisted research and formalization prepared at
the maintainer's direction; no human line-by-line review is claimed.
