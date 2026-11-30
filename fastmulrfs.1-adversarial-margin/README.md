# FastMulRFS with adversarial families and nonidentical genes

Question **`fastmulrfs.1`** asks whether the 2020 FastMulRFS consistency guarantee survives sufficiently rare adversarial gene duplication and loss. This directory provides a quantitative sufficient regime and an explicit obstruction to the source's unrestricted nonidentical-gene claim.

## Results

Let `p` be the probability that a compressed, complete family equals the true species tree, and `q` the probability that a family contains an incompatible split.

- **IID consistency for `p > q`.** The actual constrained FastMulRFS estimator has error probability at most `(1 - p - q + 2 sqrt(pq))^m` when `q > 0`, and at most `(1-p)^m` when `q = 0`. There is no multiplier for the number of species or competing trees.
- **Independent nonidentical families.** For any common tilt `0 < z ≤ 1`, the error is at most `∏ᵢ(1-pᵢ-qᵢ+pᵢ z+qᵢ/z)`. The finite product law is constructed from actual family observations; categories are derived from those observations.
- **Weighted deterministic certificate.** If complete true-family weight exceeds adversarial-family weight, the true tree is uniquely optimal and appears in the allowed search space. More strongly, it suffices that **each true split's complete compatible witness weight** exceeds total adversarial weight; witnesses may be different unresolved families.
- **Necessary information condition.** An explicit duplication-only quartet process has no-event probability `pᵢ=1/(i+2)^2` and zero adversarial probability. The chance of all-star compressed data after `m` genes is exactly `(m+2)/(2(m+1)) ≥ 1/2`. Two distinct species trees yield the same all-star data, preventing any selector from being consistent for both. Positive information probability for every gene is insufficient without accumulation.
- **Sharpness of the probability summary.** A mixture of actual no-event, complementary-loss, and duplication-only histories has expected quartet-score gap exactly `p-q`. This is sharpness over mixtures of valid histories, not a claim about every fixed homogeneous birth–death parameter model.

The score bounds allow missing taxa, unresolved compressed families, and unbounded original gene-copy counts. The tree-to-split representation, published multree reduction, and exact constrained optimization are cited background. The formal estimator theorem states the same optimization and search-space guarantee explicitly.

## Status

**Source-reviewed, uncompiled Lean research draft.** The manuscript's seven numbered results are paired with source proofs, and 31 standalone Challenge/Solution targets match exactly. Proof files contain no `sorry`, `admit`, custom axiom, or `native_decide`; only the Challenge has deliberate proof placeholders. Mathematical review was performed independently by the parent agent and a separate research agent.

No Lean elaboration, kernel verification, executed axiom audit, Comparator run, NanoDa run, Palomar submission, or acceptance is claimed. Specialist novelty review and human mathematical review remain pending. The broad catalogue question is **partial**: the IID regime is sufficient, the literal unrestricted nonidentical interpretation is obstructed, and general fixed birth–death consistency outside the condition remains open.

## Paper and formalization

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Definitions](lean/FastMulRFS/Defs.lean), [split influence](lean/FastMulRFS/Splits.lean), [profile certificates](lean/FastMulRFS/Robustness.lean), [probability bounds](lean/FastMulRFS/Probability.lean), [actual estimator transfer](lean/FastMulRFS/Estimator.lean), [literal genealogies](lean/FastMulRFS/Examples.lean), and [decision-theoretic obstruction](lean/FastMulRFS/Obstruction.lean).
- [Exact target list](checks/targets.json), [Challenge](lean/palomar/FastMulRFS/Challenge.lean), [Solution](lean/palomar/FastMulRFS/Solution.lean), [Comparator configuration](lean/palomar/FastMulRFS/comparator.json), and [v0.4 metadata](lean/palomar/FastMulRFS/formalization.yaml).
- [Audit and source record](AUDIT.md), [submission instructions](SUBMISSION.md), and [question checkpoint](QUESTION.md).

## Verification

```sh
python3 checks/verify.py
python3 checks/audit.py
python3 checks/package.py
```

The independent checker uses graph cuts and separately pruned trees. Its current report records 450 restrictions, 6,750 influence comparisons, 27,000 profile comparisons, 727 exact rational probability checks, five literal multree checks, and 101 telescoping products. These computations verify finite instances and do not replace the general proofs.

To perform the pending Lean checks:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/FastMulRFS/comparator.json
```

Lean and Mathlib are pinned to `v4.37.0-rc1`; the exact manifest follows the reference project. Comparator keeps its usual sandbox and standard permitted axioms. The package archive includes all source files, the manuscript, metadata, check scripts, and a checksum manifest.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex agents drafted the mathematics, Lean source, paper, checks and package, with separate mathematical/source review. This draft does not imply endorsement by the original authors. Apache-2.0, as in the parent repository.
