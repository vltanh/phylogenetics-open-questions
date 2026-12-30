# Bent log-concavity on finite stars

Partial result for [takazawa2022.5](../../../questions/takazawa2022.5.json).

The finite union is over fixed ray supports with a common finite origin. Global comparison assumes attained component fits. The likelihood classification uses unit observations on distinct arms with strictly positive weights. The interval profiles allow nonnegative residual mass, and equality forces the chord profiles and zero residual mass. The paper interprets these profiles as densities on the star.

## Result

For every finite star with `k` rays and bend factor `κ ≥ 1`, the Takazawa–Sei boundary rule is exactly the union of `k` convex log-profile classes. Each component is ordinary geodesic log-concavity after stretching one ray by `κ`. When the component optima exist, global fitting reduces to at most `k` convex fits followed by objective comparison. This is an exact mathematical reduction. Floating-point optimization is not a certificate of an exact transcendental optimum.

For two observations at unit radius on distinct rays, with positive weights `p` and `1 − p`, the manuscript proves the global likelihood bound over all admissible densities, constructs its attaining densities, and classifies every optimum.

- If `κ > 1` and `p = 1/2`, there are exactly **two** distinct MLEs.
- If the weights differ, there is one MLE, favoring the heavier observation.
- The competing orientation at unequal weights has an interior optimum exactly when `|p − 1/2| < (κ − 1)/(4(κ + 1))`.
- For `κ = 1` and equal weights the unique MLE is uniform on the two unit arms.

At the source parameter `κ = 2`, the equal-weight optimum is approximately `d = 0.4672304953620438`, with log-likelihood gain `0.0393462076` over the symmetric uniform fit. These decimal values are illustrations. The existence, optimality, multiplicity, and phase transition are proved analytically. An independent exact rational certificate proves strict improvement at an explicit rational parameter.

This is a finite-star result and a partial answer to the original request for shape constraints beyond one dimension. It does not settle higher-dimensional BHV bending. The source's ordinary uniqueness theorem is almost sure under density sampling. The symmetric counterexample only disproves unconditional deterministic uniqueness and a direct convex-class argument. Almost-sure uniqueness for the bent class remains open.

See the [source model](docs/source-audit.md) and [scope](docs/selection-audit.md).

## Deliverables

- [Draft paper](docs/paper.pdf), with [LaTeX source](docs/paper.tex).
- [Formal scope and correspondence](FORMAL_SCOPE.md).
- Canonical Lean library in `lean/BentLikelihood/`.
- Independent Palomar `Challenge.lean`, standalone `Solution.lean`, strict comparator configuration, and v0.4 metadata in `lean/palomar/BentLikelihood/`.
- [Numerical convex-fit implementation](checks/fit_bent.py), [independent verification](checks/verify.py), and recorded outputs.
- [Submission instructions](SUBMISSION.md), deterministic archive, and checksums.

## Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

The [verification record](docs/verification.md) distinguishes exact inequalities from numerical output.

## Reproduce

```sh
python -m pip install -r checks/requirements.txt
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
python checks/static_review.py
python checks/package.py --check
```

```sh
python checks/fit_bent.py --kappa 2
```

The solver reports each orientation and the `all_subproblems_converged` and `global_comparison_complete` flags. A failed orientation prevents a complete global comparison. The one-ray support case is handled as an ordinary interval fit. A sample supported on one point is rejected because the nonparametric likelihood is unbounded.
