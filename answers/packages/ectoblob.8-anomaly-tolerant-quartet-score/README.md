# Centered-square quartet scores in the anomaly zone

**Verification, 29 November 2026.** The pinned Lean build and axiom audit passed. Sandboxed Comparator accepted all 12 targets. The draft notes below record the original review.

**Question:** [`ectoblob.8`](https://doi.org/10.64898/2026.05.28.728501): obtain a resolution of the tree of blobs without assuming that cut quartets are nonanomalous.

**Draft result:** score a displayed quartet of probability `p` by `(3p − 1)²`. Every population global optimum retains every split for which singleton replacement preserves the quartet score vectors and each crossing quartet strictly prefers that split. For a cut CF `(p,q,q)`, the preference is exactly

`(3p − 1)² − (3q − 1)² = 3(p − q)² > 0`,

including anomalous `p < q`. The paper explains why the standard NMSC supplies the two bridge conditions generically, at arbitrary blob level. This is a proposed population solution to the starting-tree question. Efficient global optimization, specialist review, and a complete formal model correspondence remain open here.

## Deliverables and scope

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex), with literature review and full mathematical arguments.
- [Lean draft](lean/AnomalyScore/Main.lean): concrete finite four-point distances, a literal feasible graft, its exact average score gain, the optimizer theorem, deterministic robustness, the unique quadratic transform, and unbiased count identities.
- [Independent Palomar Challenge](lean/palomar/AnomalyScore/Challenge.lean), [Solution](lean/palomar/AnomalyScore/Solution.lean), [Comparator configuration](lean/palomar/AnomalyScore/comparator.json), and [metadata](lean/palomar/AnomalyScore/formalization.yaml): **12 theorem targets**.
- [Exact reference solver and weight exporter](checks/infer.py), [independent graft check](checks/independent_graft.py), and [binomial expectation check](checks/count_check.py).

**Verification status:** the mathematical argument and Lean source were reviewed by agents. Lean compilation was deliberately omitted as requested. No Lean-kernel, NanoDa, Comparator acceptance, human peer review, or Palomar registration is claimed. The library and Solution contain no intended proof admissions; only the independent Challenge has deliberate placeholders. The package is structured for a later verifier run and submission.

The formal theorem has explicit finite-table hypotheses. The Lean code does **not** define the full NMSC process, prove the Buneman representation theorem, construct the permutation-counting identification with an unordered global quartet table, or formalize probability measures and concentration. The paper gives the network first-coalescence/exchangeability argument separately and identifies the published cut-CF theorem it uses. These are not hidden assumptions that assert the optimizer's conclusion.

## What is proved in the draft

| Paper | Lean declaration | Content |
| --- | --- | --- |
| Lemma 1 | `centered_square_gap` | Exact positive cut advantage, including anomalies |
| Theorem 2 | `quadratic_characterization` | All scalar quadratic transforms that always favor the distinct cut entry |
| Lemma 3 | `graft_isTreeMetric` and topology helpers | Literal graft distances remain feasible and have the specified quartet restrictions |
| Theorem 4 | `graft_sum_identity`, `exists_graft_ge_gain` | Average gain equals the crossing-quartet deficit; some graft attains at least that gain |
| Corollary 5 | `optimizer_contains_bridge` | Every global optimum displays the bridge under the explicit table conditions |
| Theorem 6 | `approximate_optimizer_deficit` | Under uniform objective error `E` and optimization error `η`, deficit is at most `2E + η` |
| Lemma 7 | `centered_square_lipschitz` | Per-entry error grows by at most a factor of 12 |
| Proposition 8 | Four count-score identities in `Algebra.lean` | Unbiased two-gene score, integer implementation, and plug-in correction |

For a split `A | B`, the actual graft retains within-block distances and sets

`d′(x,y) = d(x,b) + 1 + d(a,y)` for `x ∈ A`, `y ∈ B`.

The proof checks triangle inequalities and all sixteen block patterns of a quartet. This feasibility result is proved from the formula. The optimization proof does not assume an abstract improvement operation.

The score uses ordered quartet embeddings normalized by 24, 6, and 4 in its five block classes. For a permutation-consistent CF table, this is the ordinary sum over unordered four-sets. The main finite result is slightly more general and permits arbitrary scores in those block classes.

## Inference and limitations

For `m ≥ 2` genes and topology count `K`, an unbiased alternative is

`U_m(K) = 9K(K−1)/(m(m−1)) − 6K/m + 1`.

For a common sample size, maximizing these scores is equivalent to using the integer weight `3K² − (2m+1)K`. When sample sizes differ, retain each quartet's denominator; informative missingness is not modeled by this package.

The reference solver enumerates all `(2n−5)!!` labelled unrooted binary trees. It is exact and exponential, with an eight-taxon default limit. The weight exporter supports larger complete tables. A heuristic optimizer or a restricted ASTRAL search is not covered automatically: the population proof needs the relevant grafts to remain available. No polynomial-time optimization claim is made. The method supplies a resolution; it does not contract its additional edges to identify the exact tree of blobs.

The paper also derives a conservative sampling bound from the deterministic result and the standard Hoeffding inequality. It allows quartet estimates from the same genes to be dependent, but assumes independent, accurately observed genes and a positive population cut margin. This probabilistic argument is paper-only.

## Reproduction

Source checks and exact arithmetic checks, requiring only Python's standard library:

```sh
python3 lean/scripts/check_alignment.py
python3 checks/count_check.py
python3 checks/independent_graft.py
python3 checks/infer.py checks/anomalous_example.json
python3 checks/infer.py checks/anomalous_example.json --mode unbiased
python3 checks/infer.py checks/anomalous_example.json --weights-only
```

The example has counts `(2,4,4)`. Both transformed objectives select `ab|cd`, the distinct but less frequent topology. The source check verifies exact copied definitions, exact Challenge/Solution/library theorem headers, and absence of source admissions in the library and Solution. It does not run Lean.

The independent graft audit checked all 3, 15, 105, and 945 binary trees for 4–7 taxa, respectively, with one nontrivial designated split at each size: **12,387 literal grafts**. These exact checks are evidence for review, not the all-size proof. The count check verified **76 exact binomial expectations** and the anomalous four-taxon inference example.

Run these commands to reproduce the formal checks.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/AnomalyScore/comparator.json
```

Lean/Mathlib are pinned to `v4.37.0-rc1`. The Palomar project path is `ectoblob.8-anomaly-tolerant-quartet-score/lean`; use the published PR commit as the immutable source revision. The pinned Lean build and axiom audit passed for all 12 targets. The metadata describes the model assumptions used by the formalization.
The [submission handoff](SUBMISSION.md) lists the prepared files and pending verifier steps.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI Codex agents developed the argument, wrote the draft sources, independently checked the metric construction and model reasoning, and prepared the package. Specialist mathematical review and publication-priority checking are outstanding. Apache-2.0, under the repository [license](../../../LICENSE).
