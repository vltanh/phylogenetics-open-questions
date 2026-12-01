# Exact sequential quartet tests under within-locus dependence

**Question:** `nanuq.3` (Allman, Baños and Rhodes, 2019): how to account for dependence
between quartet counts obtained from the same gene trees.

**Result:** an exact finite-sample procedure for rejecting the cut-CF null (at least two equal
entries), with a practical count update, bounded-stopping FDR control, and a separate
familywise option for false non-cut seed labels. The method needs no estimated covariance
matrix or fitted species network. This is a **constructive partial answer** using established
betting and e-BH ideas; publication priority and power relative to existing methods remain open.

The [paper](docs/paper.pdf), [LaTeX source](docs/paper.tex), [Lean proof](lean/QuartetEvidence/Main.lean),
and [Palomar files](lean/palomar/QuartetEvidence/) follow the reference package layout.

## What is proved in the draft

For each quartet and each of its three pairs of categories, keep the selected counts `a,b`.
The exact capital is `2^(a+b) a! b! / (a+b+1)!`. The minimum of the three accumulated
capitals is an e-value under the union of the three equality-axis nulls, including the star.

| Result | Scope |
| --- | --- |
| Exact count recurrence | Updates two pair capitals per observed quartet; skips must be planned from earlier complete loci. |
| Cut-null e-value | Valid at any one common stopping rule with a fixed finite horizon. |
| e-BH FDR | At most `alpha * (# true nulls) / M`, with arbitrary dependence across quartet coordinates. The universe of `M` hypotheses is fixed before data. |
| Familywise crossing bound | Probability of ever making a false seed rejection is at most the sum of its fixed budgets, through every finite horizon. |
| One-locus characterization | Every factor valid for the full cut null is at most one on every outcome. |
| Selection counterexample | Using another coordinate of the same locus to decide whether to bet can increase null expected wealth to `1 + b/2`. |

All **22 target statements** exactly match the independent Challenge and Solution headers.
The finite-history theorem derives the mean-capital identity from conditional category-mass
equality; it does not assume that identity in place of proving it.

## Use the exact reference implementation

```sh
python3 checks/evidence.py examples/counts_trace.json --alpha 1/20 --fwer 1/20
python3 checks/evidence.py examples/counts_trace.json --alpha 1/20 --stop-when-rejected
python3 checks/verify.py
python3 checks/audit_source.py
```

Input fixes the complete quartet universe and supplies one map of observed categories per
locus. Values are `0`, `1`, or `2`, with consistent category labels for each quartet. A missing
entry skips that quartet. The observation plan must be chosen before reading the current
locus; arbitrary informative missingness is not automatically valid. The example is a
deterministic signal fixture, not a biological simulation.

The API requires `alpha` and `fwer` to be selected before observing data and unchanged across
reports; it rejects changes after the first report. e-BH reports are valid at any one bounded
stopping time. Their union across reports and retrospectively chosen past reports are not
covered. `fwer_crossings` is the separate cumulative crossing output.

## Validation performed

- 3,280 exact predictable sparse count paths.
- 108 exact joint whole-locus laws with dependent coordinates, sampling schedules and stopping rules.
- Six deeper exact crossing calculations through 60 loci, all with nonzero rejection probability.
- 67,860 deterministic FDP/self-consistency certificates.
- 125 one-locus obstruction cases and four illegal-selection examples.
- One nontrivial CLI signal fixture.
- Shared definitions and all 22 theorem headers match exactly. No proof admissions or added axioms
  occur in the library or Solution; 22 intentional placeholders occur only in the Challenge.
- Submission metadata validates against the official v0.4 schema.

The pinned build and sandboxed Comparator passed all 22 targets with Lean’s
default kernel and NanoDa. An enforcing audit checked the permitted standard
dependencies of 151 local declarations. [Verification commands](SUBMISSION.md)

## Boundaries that matter

The mathematical model is finite histories with a law on the complete next locus. For each
true cut quartet, one fixed pair of categories must have equal conditional probability after
every history. Independent correctly observed gene trees with a cut CF satisfy this condition;
an unconditional equality under arbitrary across-locus dependence need not.

The FDR theorem concerns rejected quartet nulls. It does not give an FDR or correctness bound
for a final tree of blobs: a bad seed can propagate through a closure algorithm. The familywise
option controls false seeds, but full pipeline consistency additionally needs power,
identifiability, and a correct reconstruction algorithm. No such pipeline theorem is claimed.

The three-axis cut model includes anomalous distinct-minority CFs. It is broader than the
ordinary three-ray tree-quartet model. No graph-pruning, coalescent, gene-tree estimation-error,
or continuous-time process formalization is asserted.

## Prior work and attribution

- [NANUQ (2019)](https://doi.org/10.1186/s13015-019-0159-2) states the dependence question.
- [Cai–Ané (2021)](https://doi.org/10.1093/bioinformatics/btaa863) already calibrates dependent
  quartet outliers for goodness-of-fit to a candidate network.
- [Wang–Ramdas (2022)](https://arxiv.org/abs/2009.02824) introduced e-BH and its guarantee under
  arbitrary dependence. That general principle is prior art.
- Wang, Dandapanthula and Ramdas (2025) establish stopped e-BH for e-processes
  valid under the same global filtration. Here each history contains all
  completed loci. [Stopped e-BH](https://doi.org/10.1016/j.spl.2025.110512)
- [Shafer et al. (2011)](https://doi.org/10.1214/10-STS347) covers established betting evidence.
- [TINNiK (2024)](https://doi.org/10.1186/s13015-024-00266-2) supplies the broader phylogenetic
  cut-model context, not a theorem proved by this package.

The authoring AI agent wrote the draft; another agent reviewed the core finite mathematics.
No human line-by-line review, source-author endorsement, external submission, or acceptance
has occurred. [RESEARCH.md](RESEARCH.md) records priorities and unresolved work.
