# HD-prevalence reference tester

Run either example with Python 3.10 or newer:

```bash
python solver/hd_permutation.py solver/example.json
python solver/hd_permutation.py solver/stratified_example.json
python checks/verify.py
```

`rows` contains equal-length amino-acid alignment strings. The tester deletes
`-` gaps when detecting the HD dyad. It preserves the full column shared by all
taxa during each permutation. Other residue identities are irrelevant to this
statistic and can safely be merged into the X class inside its counting
algorithm; column labels and multiplicities are still counted exactly.

## Null and strata

The exact guarantee requires the **joint distribution of columns** to be
invariant under the allowed shared permutations. It does not require leaves to
be independent. It is not a test of every possible neutral evolutionary model.

Optional `strata` gives one fixed scalar class per column. Only columns within
the same class exchange positions. An optional known `root` sequence is a
convenience alias for its letters as stratum labels; it is not inferred by the
program. For a fixed-ancestor independent-site substitution model, sites with
the same ancestral residue and rate/process class can share a stratum. Combine
ancestral residue, rate, and other fixed site classes explicitly if needed.
Neither `root` nor `strata` repairs a model with unmodeled dependence or classes
chosen from the motif statistic after inspecting the order of sites.

## Statistics

- `mode: "count"` tests the number of motif-bearing rows in one specified
  `clades` entry, defaulting to all rows.
- `mode: "scan"` uses the maximum fraction of motif-bearing rows over every
  supplied candidate clade. This entire maximum is recomputed for every
  permutation, so the choice among those candidates is included in calibration.
- `mode: "centered_scan"` subtracts each clade's exact null mean fraction before
  taking the maximum. Each row marginal probability uses the same exact DP
  with a single row. An independent inclusion-exclusion formula is used only
  as a small-case test oracle.

Clades use zero-based row indices. `min_clade_size` excludes smaller candidates.
The family must be fixed in advance or invariant under the permitted column
permutations. The program does not infer a tree or invent a family of clades.
Raw-prevalence scans with singletons can have little power, so the examples use
a minimum size of two. More filtering choices are part of the scientific test
design, not quantities to tune after examining the permutations.

## Exact and Monte Carlo calculations

The default `method: "exact"` returns an integer labelled-tail count and an
exact rational probability. The denominator is the product of the factorials
of stratum sizes; without strata it is the factorial of the alignment width.
Equal columns remain distinct labelled objects. A mixed-radix count vector
merges indistinguishable remaining columns; a three-state automaton for every
taxon records whether HD has been seen and, otherwise, whether its last nongap
residue was H. The recurrence multiplies each transition by the remaining
multiplicity of that column type. An optional rational `threshold` computes a
general upper-tail probability. It is a significance p-value for the observed
statistic only when the threshold equals that observed statistic.

`max_states` limits the largest retained dynamic-programming layer, defaulting
to 500000. Exceeding it raises an explicit error without a partial probability.
Use JSON `null` to remove the limit. The exact algorithm can require exponential
time and memory; the manuscript gives its parameter bound and a counting
hardness result.

`method: "monte_carlo"` uses a number of `replicates` fixed before simulation,
a reproducible integer `seed`, and the conservative p-value
`(1 + exceedances) / (1 + replicates)`, counting ties as exceedances. Do not stop
early depending on observed simulation scores. Its statistical theorem assumes
ideal independent uniform permutations; this prototype uses Python's
pseudorandom generator and does not certify the generator.

These are prototypes, not empirical claims about power, speed on large
alignments, or calibration under a fitted biological model. The Python
implementation is checked against independent finite enumeration; it is not
mechanically extracted from Lean.
