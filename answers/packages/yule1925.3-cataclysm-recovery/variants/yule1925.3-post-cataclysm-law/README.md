# Exact genus-size laws after partial mass extinction and recovery

**Question:** `yule1925.3`, Yule (1925), pp. 59–60. **Mathematical status: Claimed.** The pinned Lean build and seven Solution axiom checks passed. Novelty remains provisional.

The original problem asks for the genus-size distribution after a species-level independent extinction event and subsequent evolution. We obtain the entire probability generating function for Yule's expected-frequency law, with any pre-event distribution, at every recovery time and every positive survival probability. The formula includes new genera, not just surviving old genera, and iterates through arbitrary finite sequences of shocks. This settles the original distribution question in the stipulated model. It is not a formula for the expectation of the random empirical ratio in a finite realization.

* [Draft paper](docs/paper.tex): definitions, prior work, proof, generalization and formalization boundaries.
* [Lean definitions](lean/YuleRecovery/Defs.lean), [proofs](lean/YuleRecovery/Main.lean).
* [Palomar](lean/palomar/YuleRecovery/): matching Challenge and Solution, Comparator configuration and formalization metadata.
* [Exact checks](checks/verify.py): rational thinning/growth and coefficient checks.

The paper distinguishes the standard independent-branching PGF and expected birth-count identities (model derivation in prose) from the Lean theorems for the resulting explicit integral and its normalization, composition and stability. The library and Solution proofs depend only on `propext`, `Classical.choice`, and `Quot.sound`. The independent Challenge contains the intended theorem placeholders.

## Reproduction

```sh
python3 checks/verify.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/YuleRecovery/comparator.json
```

The project builds on pinned Lean/Mathlib v4.37.0-rc1. The independent checker passed 216 rational coefficient checks and 162 kernel identities. Comparator and NanoDa replay remain pending.

## Selection and prior work

At main commit 1c274921c61b55d0fc9e338b1316b51c467b7685, questions.tsv has 6,599 data rows; 826 are tagged theoretical/open problem/open and have no draft path. Yule's two extinction questions are the oldest such rows. The PR-title searches for yule1925 and cataclysm, the question-path map and drafts.tsv found no prior package. This package extends the [primary geometric-mixture result](../../README.md) to arbitrary positive-integer pre-shock size laws. The separate fit question is `yule1925.2`.

Yule: https://doi.org/10.1098/rstb.1925.0002 (original scan https://www.uvm.edu/pdodds/research/papers/others/1925/yule1925a.pdf). Reed and Hughes (2007), https://doi.org/10.1186/1742-4682-4-12, studies whole-lineage cataclysms and a different new-genus intensity, and explicitly identifies partial within-genus extinction as further work. The standard geometric pure-birth law is classical. Search terms included Yule cataclysm, post-cataclysmic genus size, binomial thinning, and Yule process immigration; no direct resolution of the precise Yule model was located, not a proof of priority.

Other screened older rows: Cavalli-Sforza and Edwards (1967) negative unconstrained least-squares edges requires clarification of the input metric class; Chvátal–Sankoff binary LCS constant/variance are substantially harder; minimum quartet inconsistency is a separate approximation problem. The oldest exact-law question was selected before these.

License: Apache-2.0, repository license.
