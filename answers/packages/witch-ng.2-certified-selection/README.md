# Greedy profile selection and exact search on nested training sets

Partial result for [witch-ng.2](../../../questions/witch-ng.2.json).

For k retained profiles and loss factor R, greedy descent can miss k models that each beat every visited score by a factor greater than R on a query of length O(log(kR+1)). For finite nonnegative path sums, componentwise maxima give a search with exact top-k prefixes under score and identifier ties. On H leaves the search takes at most 2H−1 score evaluations.

For the literal training rows and query `(AC)^t` with `t ≥ 3`, both Hierarchical and EarlyStop choose the root. The ratio to the unique optimum is `4 (1677/3136)^t`. In the replicated family, `(16/9)^t > 4kR` suffices for strict loss by a factor greater than `R`. At `k = 10`, a query of length 14 suffices for `R = 1` and length 30 for `R = 100`.

The exact search ranks larger scores first and resolves ties by smaller identifier. For a fixed selected set, a common positive denominator cancels from consensus comparisons even with nongap multiplicities.

The failure applies to ungapped profiles fitted by add-one smoothing on a prescribed training tree. The exact algorithm and synthetic benchmarks concern finite Forward sums. Ranking corrected HMMER scores and measuring end-to-end speed and alignment accuracy in WITCH-NG remain open.

## Proofs and checks

The [paper](docs/paper.pdf) and [statement map](docs/THEOREM_MAP.md) describe the [definitions](lean/CertifiedSelection/Defs.lean) and [proofs](lean/CertifiedSelection/Main.lean). See the [review](REVIEW.md), [literature](docs/LITERATURE.md), [project configuration](SUBMISSION.md) and [source archive](palomar-submission.zip).

`checks/selector.py` uses rational coefficients and zero padding for unequal state ranges. Run the checks with Python 3.11 or later and PyYAML. Supply a v0.4 schema path to the static audit for metadata validation with jsonschema.

```sh
python3 checks/verify.py
python3 checks/selector.py --top 2
python3 checks/static_audit.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
```

The [results](checks/results.json) compare each synthetic search with exhaustive sorting. Median query times exclude the separately measured index construction. The prebuilt index saves time on separated profiles and incurs overhead on loose envelopes. Timings depend on the machine. Running the benchmark rewrites the results file. Verify the packaged sources with `python3 checks/build_package.py --check` before rerunning the benchmark.
