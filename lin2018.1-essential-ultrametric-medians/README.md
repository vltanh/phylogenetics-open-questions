# Nonstar unique tropical medians of essential ultrametric samples

This directory addresses [`lin2018.1`](https://doi.org/10.1137/16M1071122), Lin and Yoshida's Conjecture 23: must the only tropical Fermat–Weber tree of an essential sample be the star tree?

The answer to that universal formulation is **no**. We prove a general construction: every positive ultrametric with at least three distinct distance levels is the unique **ambient** tropical median of an essential sample of ultrametrics with exactly the same distance order. The sample lowers one distance level at a time by a small positive amount.

## Result

For a partition into `k ≥ 3` nonempty coordinate blocks, set `v_i = u − ε 1_{B_i}`. The main inequality is

```text
Σ_i d_tr(x, v_i) ≥ k ε + d_tr(x, u).
```

For `ε ≥ 0`, the objective at `u` is `k ε`, so its projective class is the only minimizer. For `ε > 0`, different sample points are distance `2 ε` apart, whereas every point is distance `ε` from `u`; each observation is strictly worse than `u` against the other observations. This proves essentiality directly.

The ultrametric construction chooses the blocks to be the equal-distance classes and takes `ε` below the smallest distance and every positive gap. Positivity, symmetry, the strong triangle inequality, and preservation of every distance comparison are proved in Lean on actual taxon pairs.

An explicit example, in pair order `01, 02, 03, 12, 13, 23`, is:

| Vector | Coordinates |
|---|---|
| Unique median `u` | `(2, 4, 6, 4, 6, 6)` |
| Observation 1 | `(1, 4, 6, 4, 6, 6)` |
| Observation 2 | `(2, 3, 6, 3, 6, 6)` |
| Observation 3 | `(2, 4, 5, 4, 5, 5)` |

All have the same hierarchy: `0,1` join first, then `2`, then `3`. The median is not a star. Its objective is `3`; an arbitrary candidate has objective at least `3 + d_tr(x,u)`.

We also prove stability for perturbed observations `w_i`: if the perturbed objective of `x` is within `η` of that of `u`, then

```text
d_tr(x,u) ≤ η + 2 Σ_i d_tr(v_i,w_i).
```

## Scope and source interpretation

The source's Section 4 studies essential samples and uniqueness in `FW(S) ∩ U_N`. Its Example 22 has many ambient medians but only one ultrametric median. We preserve essentiality and prove the stronger ambient uniqueness, so the result does not rely on those two possible ambiguities.

The construction works on arbitrary finite taxon sets with at least three distance levels. It does not classify all attainable centers with one or two levels or settle an almost-sure statement under a particular sampling distribution. The exact universal Conjecture 23 is already contradicted by the displayed four-taxon example.

The literature review in [the paper](docs/paper.pdf) distinguishes this result from the known polytrope and minimum-cost-flow algorithms and from the existence of medians in spaces of M-ultrametrics. The draft is not a new algorithm for arbitrary sample medians.

## Paper and Lean alignment

The complete manuscript is [docs/paper.tex](docs/paper.tex), with [PDF](docs/paper.pdf). Every numbered result has the same proof in Lean:

| Paper | Lean declarations |
|---|---|
| Theorem 1.1 | `ultrametric_realization` |
| Theorem 2.1 | `partition_gap` |
| Proposition 2.2 | `center_distance`, `sample_distance` |
| Corollary 2.3 | `partition_median_iff`, `partition_essential` |
| Proposition 3.1 | `block_same_order`, `block_is_ultrametric` |
| Theorem 4.1 | `four_counterexample` |
| Theorem 5.1 | `median_stability` |

All declarations are in namespace `EssentialMedian`. Oriented off-diagonal taxon pairs duplicate the usual unordered coordinates, which does not change their maximum or minimum.

## Reproduce

Lean and Mathlib are pinned to `v4.37.0-rc1`.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
python3 scripts/check_statements.py
lake env lake comparator --config=palomar/EssentialMedian/comparator.json
cd ..
python3 checks/verify.py
tectonic -X compile docs/paper.tex --outdir docs
```

`lake build` checks the proof library and Palomar Solution. The Challenge has six intentional `sorry` statements; it is never imported by the Solution or the proof library. The source checks reject proof holes, custom axioms, unsafe declarations and `native_decide` in the solutions. The axiom audit prints the dependencies of every numbered result and the Palomar wrappers.

**Verification status:** source signature and definition checks pass; the proof compilation and Comparator results are recorded in the PR checks. Do not infer successful kernel verification from the presence of the source files alone.

The independent checks use Python's standard library and exact rational arithmetic. They verify the four-taxon data and a finite set of gap examples. They are supplementary checks; the arbitrary-cardinality assertions are proved by the Lean theorems.

## Palomar package

`lean/palomar/EssentialMedian/` contains an independent Challenge, a Solution, `comparator.json`, and `formalization.yaml`. The Challenge's definitions are copied byte for byte from `lean/EssentialMedian/Defs.lean`. All six theorem signatures are checked against both the library and the Solution by `scripts/check_statements.py`. The submission project path is `lin2018.1-essential-ultrametric-medians/lean`.

## Credits and review

The-Anh Vu-Le directed the work. OpenAI Codex developed the construction and proofs and wrote the manuscript, Lean code and checks. No endorsement by the source authors or human review is claimed. License: Apache-2.0, as in the repository.
