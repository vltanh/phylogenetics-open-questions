# Nonnegative OLS topology existence

**Question:** cavallisforza1967.12 (1967) · **Mathematical status: Claimed** · **Lean status: uncompiled draft, partial coverage of strengthening**

[Draft manuscript](docs/paper.md) gives a complete negative answer for arbitrary dissimilarities and a positive existence/equivalence theorem for all metric inputs. The original question is not merely about whether a constrained least-squares minimum exists.

The full original negative answer is encoded in Lean for arbitrary internal split columns. The metric theorem's algebraic core is drafted in Lean, but the finite tree geometry and minimization bridge remain paper-only. See the paper's Section 5; no claim of kernel verification or Palomar acceptance is made.

## Verified proofs and duplicate submissions

| Argument | Canonical package | Verified duplicate |
| --- | --- | --- |
| Balance of refinement directions | [#515](variants/cavallisforza1967.12-balanced-least-squares/) | [#489](variants/cavallisforza1967.12-positive-ols/), six audited targets |
| Residual block equations and finite descent | [#492](variants/cavallisforza1967.12-nonnegative-ols/) | [#506](variants/cavallisforza1967.12-nonnegative-ols-pr-506/), eleven audited targets |

[#514](variants/cavallisforza1967.12-nonnegative-ols-pr-514/) gives a direct proof with all edge lengths constrained nonnegative and derives the exact Euclidean quartet loss gap. All of these packages use the same catalogue question. The numbered PR archive preserves each submission's original files.

## Layout

- `docs/paper.md`: complete draft manuscript, proofs, prior work, and theorem mapping.
- `lean/MetricOLS/Main.lean`: standalone library proof draft.
- `lean/palomar/MetricOLS/{Challenge,Solution}.lean`: standalone matching statements and proposed solutions.
- `lean/palomar/MetricOLS/comparator.json`, `formalization.yaml`: Palomar metadata.
- `lean/scripts/Audit.lean`: planned axiom audit.

## Reproduction

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

No build was requested or performed. Do not submit to the registry until the solution compiles, Comparator passes, and the remaining formalization scope is accepted or completed.

References: Cavalli-Sforza & Edwards (1967), Felsenstein (1997), Hosseini et al. (2022); see manuscript.
