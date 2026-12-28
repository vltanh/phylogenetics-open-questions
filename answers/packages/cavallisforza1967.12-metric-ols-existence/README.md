# Nonnegative OLS topology existence

**Question:** cavallisforza1967.12 (1967). **Lean verification:** all seven configured targets passed the pinned build and local axiom audits.

The original question asks whether a change of tree topology can remove negative ordinary least-squares branch estimates. The manuscript gives a negative answer for arbitrary dissimilarities and proves existence of a nonnegative unconstrained OLS fit for metric inputs. [Manuscript](docs/paper.md).

The signed-star obstruction is formalized for arbitrary internal split columns. The manuscript also gives a squared-Euclidean simplex obstruction for every number of taxa at least three. The metric-input results appear in the residual-block and balanced-projection variants, while this package supplies the all-size cut-model obstruction. [Residual-block proof](variants/cavallisforza1967.12-nonnegative-ols/README.md), [balanced-projection proof](variants/cavallisforza1967.12-balanced-least-squares/README.md).

## Verified proofs and duplicate submissions

| Argument | Canonical package | Verified duplicate |
| --- | --- | --- |
| Balance of refinement directions | [#515](variants/cavallisforza1967.12-balanced-least-squares/) | [#489](variants/cavallisforza1967.12-positive-ols/), six audited targets |
| Residual block equations and finite descent | [#492](variants/cavallisforza1967.12-nonnegative-ols/) | [#506](variants/cavallisforza1967.12-nonnegative-ols-pr-506/), eleven audited targets |

[#514](variants/cavallisforza1967.12-nonnegative-ols-pr-514/) gives a direct proof with all edge lengths constrained nonnegative and derives the exact Euclidean quartet loss gap. All of these packages use the same catalogue question. The numbered PR archive preserves each submission's original files.

## Layout

- `docs/paper.md`: complete draft manuscript, proofs, prior work, and theorem mapping.
- `lean/MetricOLS/Main.lean`: standalone library proofs.
- `lean/palomar/MetricOLS/{Challenge,Solution}.lean`: standalone matching statements and proofs.
- `lean/palomar/MetricOLS/comparator.json`, `formalization.yaml`: Palomar metadata.
- `lean/scripts/Audit.lean`: local axiom audit.

## Reproduction

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The Palomar metadata validates against schema v0.4. Comparator and NanoDa validation remain pending.

References: Cavalli-Sforza & Edwards (1967), Felsenstein (1997), Hosseini and Wormald (2022); see manuscript.
