# Budgeted profile search in WITCH-NG and the cost of missed hits

[Question](../../../questions/witch-ng.2.json) · [Paper](docs/paper.pdf) · [Proof map](docs/THEOREM_MAP.md) · [Benchmark](implementation/README.md)

A word index selects the profiles with the best matching backbone rows. WITCH-NG scores just the selected pairs and can fall back to the full ensemble on weak matches. On generated fragments the restricted pipeline reduces wall time. At a query substitution probability of 0.15 with 63 profiles, a budget of 12 gives a median speedup of 2.81 times and query-pair F1 of 0.81306. The fallback gives a speedup of 2.26 times and F1 of 0.81518. Exhaustive scoring gives F1 of 0.81536. With fixed support counts, a sharp bound controls the loss in consensus score by the mass of missed hits.

Section 7 asks for a modification and a speed evaluation. The Rust patch routes queries before HMMER, uses the upstream scoring and alignment pipeline and measures complete add calls given the backbone and guide tree. The benchmark compares the speed and accuracy of fixed budgets and a fallback with exhaustive WITCH-NG. The claim concerns the measured synthetic workloads. Exact hit recovery, universal speedup and accuracy on biological data are outside it.

For k retained profiles and loss factor R, greedy descent can miss k models that each beat every visited score by a factor greater than R on a query of length O(log(kR+1)). For finite nonnegative path sums, componentwise maxima give a search with exact top-k prefixes under score and identifier ties. On H leaves the search takes at most 2H−1 score evaluations.

For the literal training rows and query `(AC)^t` with `t ≥ 3`, both Hierarchical and EarlyStop choose the root. The ratio to the unique optimum is `4 (1677/3136)^t`. In the replicated family, `(16/9)^t > 4kR` suffices for strict loss by a factor greater than `R`. At `k = 10`, a query of length 14 suffices for `R = 1` and length 30 for `R = 100`.

The exact search ranks larger scores first and resolves ties by smaller identifier. For a fixed selected set, a common positive denominator cancels from consensus comparisons even with nongap multiplicities.

Lean proves the finite path certificate, the frontier invariant and evaluation bound, normalization, greedy failure for smoothed ungapped profiles, the word overlap and ranking rules, comparison counts, root coverage, retained hits under restriction and a sharp consensus loss bound. The software, running times, HMMER reporting behavior and alignment metrics are empirical. The hit identity assumes unchanged reports on routed pairs and fixed ranking keys. The loss bound assumes fixed nonnegative masses and bounded support totals.

## Proofs and checks

The [paper](docs/paper.pdf) and [statement map](docs/THEOREM_MAP.md) describe the [definitions](lean/CertifiedSelection/Defs.lean) and [proofs](lean/CertifiedSelection/Main.lean). See the [review](REVIEW.md), [literature](docs/LITERATURE.md), [project configuration](SUBMISSION.md) and [source archive](palomar-submission.zip).

`checks/selector.py` uses rational coefficients and zero padding for unequal state ranges. Run the checks with Python 3.11 or later and PyYAML. Supply a v0.4 schema path to the static audit for metadata validation with jsonschema.

```sh
python3 checks/verify.py
python3 checks/selector.py --top 2
python3 checks/static_audit.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
```

The [results](checks/results.json) compare each synthetic search with exhaustive sorting. Median query times exclude the separately measured index construction. The prebuilt index saves time on separated profiles and incurs overhead on loose envelopes. Timings depend on the machine.

Run `python3 implementation/report.py` and `python3 implementation/check.py` to inspect the recorded trials, and `python3 checks/build_package.py --check` to verify the archive.
