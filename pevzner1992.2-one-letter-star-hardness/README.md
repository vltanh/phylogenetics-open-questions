# Optimal ℓ-star guides on one-letter strings

**Question:** `pevzner1992.2`. **Contribution:** a restricted exact reduction strengthening known general guide intractability. **Formal status:** source-reviewed, uncompiled Lean draft.

For every fixed `ℓ ≥ 4`, the optimal communication-weighted ℓ-star guide decision problem is NP-complete even when **all strings have length exactly one** and the supplied scoring metric has positive-distance ratio arbitrarily close to one. Fixed positive costs `{2,3,4}` already suffice. The alphabet and metric table grow with the input; this is not a fixed DNA scoring result.

General ℓ-star intractability was already stated in the literature, and balanced-family approximations already avoid exact guide optimization. This directory claims the explicit restricted reduction and exact objective correspondence, rather than a first general hardness theorem. The draft is [docs/paper.pdf](docs/paper.pdf), with [LaTeX source](docs/paper.tex).

## Construction and exact result

Write `r = ℓ−1 ≥ 3`, choose `t ≥ 2`, and set `N = tr`, `λ = N−r+1`, and `M = N(r−1)`. Given a graph `G` on `N` vertices, make one distinct one-letter string for each vertex and one extra one-letter string `h`. For any fixed integer `D ≥ 2`, use distance `D` from the gap or `h` to other symbols, `D+1` between adjacent graph vertices, and `D+2` between nonadjacent distinct vertices. The zero diagonal and symmetry complete a metric.

We use **twice the usual score** throughout the paper and Lean: spoke terms have coefficient `2λ`, and within-group pairs are ordered. Let

\[
B_D=2\lambda ND+(D+1)M.
\]

Every fixed guide has an optimal alignment placing all letters in one column. For a guide centered at `h`, the score is exactly `B_D + b_G(P)`, where `b_G(P)` counts ordered nonedges inside its groups. For **every other center, every grouping, and every alignment**, the score is at least

\[
B_D+2N(N-r)>B_D+M.
\]

Thus every optimal guide uses `h`, without assuming the center in advance. The exact optimum is

\[
\mathrm{OPT}=B_D+\min_P b_G(P).
\]

The formal statement proves the equivalent threshold relation for **every integer `z`**: a guide of score at most `B_D+z` exists exactly when a partition with at most `z` ordered nonedges exists. At `z=0`, this is precisely the `K_r`-factor problem. Its established NP-completeness gives the complexity corollary.

Choosing `D=2q+3` gives positive-distance ratio at most `1+1/q`, for any fixed positive integer `q`. This scaling does not alter the exact excess correspondence or the forced center.

## Why the scope matters

The difficulty is guide selection: ordinary SP alignment is trivial on these one-letter instances. The scoring table is supplied with the input, so the reduction does not establish hardness for a fixed alphabet or a single fixed table. The exact relation concerns **additive excess**. For fixed `r,D`, the baseline is quadratic in `N` while the excess is at most linear; multiplicative APX-hardness of the total objective does not follow from this reduction.

[SOURCE_NOTES.md](SOURCE_NOTES.md) records the primary-source model, prior intractability statement, communication weights, and clique-factor theorem. [ATTEMPTS.md](ATTEMPTS.md) records the screening choices and why the initial empty-hub construction was replaced.

## Lean model and theorem map

The Challenge imports the same theorem-free [Defs module](lean/StarGuide/Defs.lean) used by the proof library. Its structures are not copied under a second namespace. A guide is a permutation of one center slot and `t` blocks of `r` leaf slots, covering every center and partition. Clique factors are bijective block assignments with all within-block pairs adjacent.

The alignment model defines each literal column entry as a letter or gap. `pairScore_is_column_sum` proves that its column-summed score equals the closed formula used by the reduction. The graph-to-alignment bridge is therefore included in the finite proof draft.

| Paper claim | Lean target |
| --- | --- |
| Metric and near-uniform distances | `scoring_is_metric`, `near_uniform` |
| Literal alignment semantics and one-column optimality | `pairScore_is_column_sum`, `canonical_is_minimum` |
| Exact hub score and lower bound for every other center | `hub_score_identity`, `nonhub_score_gap` |
| Every additive threshold and clique-factor equivalence | `exact_threshold`, `factor_threshold` |
| All optimal centers, optimal partitions, and existence | `optimal_center`, `optimal_hub_iff`, `optimizer_exists` |

These eleven declarations are repeated with identical types in the independent Palomar Challenge and Solution. The standard `K_r`-factor NP-completeness theorem and machine-time complexity analysis are cited background outside the formalization. They are not introduced as Lean axioms.

**No Lean compilation, kernel verification, runtime axiom audit, Comparator, or NanoDa check was run.** The scripts contain no solution placeholders or added axioms, but source review is not kernel verification. No human review, source-author endorsement, exhaustive novelty certification, or Palomar acceptance is claimed.

## Independent checks

[checks/check_reduction.py](checks/check_reduction.py) was written independently by the coordinating agent. Its current report is [checks/verification.json](checks/verification.json):

- All **32,768** graphs on six vertices against all **70** four-star guides: **2,293,760** guide comparisons, at `D=3`.
- **491,120** literal alignment/guide comparisons on four sample graphs, at `D=2,3`.
- **8,192** metric triangle checks, at `D=2,3,11,503`.
- **1,470** actual shortest paths in the guide graphs, checking the communication weights independently.

The package checker verifies matching signatures, independent imports, pins, metadata, and the absence of source proof holes. These finite and structural checks passed; their generalization is the mathematical argument, not an extrapolation from the counts.

```sh
python3 checks/check_reduction.py
python3 checks/check_package.py
```

Optional official metadata validation uses `jsonschema`:

```sh
python3 checks/check_package.py --schema /path/to/formalization-v04-schema.json
```

## Palomar package and future verification

Use project path `pevzner1992.2-one-letter-star-hardness/lean`. The [Palomar directory](lean/palomar/StarGuide) contains `Challenge.lean`, `Solution.lean`, `comparator.json`, and v0.4 `formalization.yaml`. Lean and Mathlib are pinned to `v4.37.0-rc1`, following the Fischer fixing-taxon reference project.

The following steps remain pending:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/StarGuide/comparator.json
```

The only intentional placeholders are the eleven Challenge statements. The Solution imports the supplied proofs and does not import the Challenge.

## Credits and license

The-Anh Vu-Le directed this work. OpenAI Codex agents using GPT-6 Astra Pro developed the restricted construction, manuscript, Lean draft and package; the coordinating agent independently checked the mathematics and exhaustive finite instances. The proof is an AI-assisted research draft requiring human review. The project uses the repository's Apache-2.0 license.

## Submission archive

[submission/source.tar.gz](submission/source.tar.gz) contains this complete directory,
including the paper, Lean project, Palomar metadata, checks, and [LICENSE](LICENSE).
[submission/SHA256SUMS](submission/SHA256SUMS) records source-file digests;
[submission/source.tar.gz.sha256](submission/source.tar.gz.sha256) records the archive digest.
The archive is prepared for formal replay; compilation and external submission remain pending.
