# Partial: Fair Proportion / Equal Splits coincidence on cluster systems

Question: **`moulton2024.5`**, Moulton, Spillner and Wicke (2024), Section 8.

**Result:** a structural characterization for arbitrary overlapping cluster systems.
The two indices agree for **every strictly positive weighting** exactly when each
cluster has uniform fractional coverage by its maximal proper subclusters and
its uncovered taxa. If all singleton clusters are present, the same condition
characterizes equality of rankings for every positive weighting. Failure gives
an explicit positive weighting with a strict pairwise ranking reversal.

**Why Partial:** equality at one fixed positive weighting can occur by cancellation;
the four-taxon example proves that this is a real remaining distinction. Other
index pairs and split-index coincidences are outside the result. Binary-tree
coincidence is existing work and is credited. Research priority is not certified.

## Read and reproduce

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Source and novelty audit](SOURCE_AUDIT.md), [repository audit](REPOSITORY_AUDIT.md),
  and [verification record](VERIFICATION.md).
- [Exact recognizer](checks/recognize.py), independent [checks](checks/verify.py),
  and [cancellation example](checks/cancellation.json).
- [Lean definitions](lean/ClusterCoincidence/Defs.lean),
  [proofs](lean/ClusterCoincidence/Main.lean), and
  [finite certificate](lean/ClusterCoincidence/Examples.lean).
- [Palomar metadata](lean/palomar/ClusterCoincidence/formalization.yaml), independent
  [Challenge](lean/palomar/ClusterCoincidence/Challenge.lean),
  [Solution](lean/palomar/ClusterCoincidence/Solution.lean), and
  [submission instructions](submission/README.md).

```sh
python checks/verify.py
python checks/recognize.py checks/cancellation.json
python checks/source_audit.py
python checks/package.py
```

The example reports `input_weight_scores_equal: true` and
`all_positive_weight_scores_equal: false`, then produces exact rational positive
weights that reverse a pair's order. The program accepts explicitly listed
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

**Lean is source-reviewed and uncompiled.** All numbered mathematical claims in
the manuscript have matched proof targets. No intentional admissions, custom
axioms, or `native_decide` occur in the proof library or Solution. Challenge
placeholders are deliberate. Source comparison and schema validation are not
elaboration, kernel verification, the supplied enforcing axiom audit, Comparator,
NanoDa, or Palomar acceptance. Those checks have not been run.

The package follows `fischer2025-perfect.3-fixing-taxon-extremum`, with the same
pinned Lean/Mathlib version. AI-assisted research and formalization prepared at
the maintainer's direction; no human line-by-line review is claimed.
