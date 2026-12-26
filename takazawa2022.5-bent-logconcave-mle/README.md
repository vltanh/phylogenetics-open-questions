# Partial — Bent log-concavity on finite stars

Question **takazawa2022.5**, in *Statistical inference and optimization in tree spaces*.

## Result

For every finite star with `k` rays and bend factor `κ ≥ 1`, the Takazawa–Sei boundary rule is exactly the union of `k` convex log-profile classes. Each component is ordinary geodesic log-concavity after stretching one ray by `κ`. Global fitting therefore reduces to at most `k` convex fits followed by objective comparison. This is an exact mathematical reduction; floating-point optimization is not a certificate of an exact transcendental optimum.

For two observations at unit radius on distinct rays, with positive weights `p` and `1 − p`, the manuscript proves the global likelihood bound over all admissible densities, constructs its attaining densities, and classifies every optimum:

- If `κ > 1` and `p = 1/2`, there are exactly **two** distinct MLEs.
- If the weights differ, there is one MLE, favoring the heavier observation.
- The competing orientation has an interior optimum exactly when `|p − 1/2| < (κ − 1)/(4(κ + 1))`.
- For `κ = 1` and equal weights the unique MLE is uniform on the two unit arms.

At the source parameter `κ = 2`, the equal-weight optimum is approximately `d = 0.4672304953620438`, with log-likelihood gain `0.0393462076` over the symmetric uniform fit. These decimal values are illustrations; the existence, optimality, multiplicity, and phase transition are proved analytically. An independent exact rational certificate proves strict improvement at an explicit rational parameter.

**Scope:** this is a finite-star result and a partial answer to the original request for shape constraints beyond one dimension. It does not settle higher-dimensional BHV bending. The source's ordinary uniqueness theorem is almost sure under density sampling; the symmetric counterexample only disproves unconditional deterministic uniqueness and a direct convex-class argument. Almost-sure uniqueness for the bent class remains open.

## Prior work

The repository audit covered 286 PR records, 307 remote heads, and their top-level research directories. No Takazawa attempt was found. Existing open-book hull results in PR 44 were excluded. The source paper supplies the boundary rule and standard log-concave fitting machinery; this package contributes the finite-union characterization and complete weighted two-observation analysis. No matching later result was found in the bounded literature search. See [source audit](docs/source-audit.md) and [family selection audit](docs/selection-audit.md).

## Deliverables

- [Draft paper](docs/paper.pdf), with [LaTeX source](docs/paper.tex).
- [Formal scope and correspondence](FORMAL_SCOPE.md).
- Canonical Lean draft in `lean/BentLikelihood/`.
- Independent Palomar `Challenge.lean`, standalone `Solution.lean`, strict comparator configuration, and v0.4 metadata in `lean/palomar/BentLikelihood/`.
- [Numerical convex-fit implementation](checks/fit_bent.py), [independent verification](checks/verify.py), and recorded outputs.
- [Submission instructions](SUBMISSION.md), deterministic archive, and checksums.

## Verification status

**Source-reviewed Lean draft, uncompiled.** No Lean compilation, elaboration, kernel checking, axiom audit, Comparator, NanoDa, or external Palomar submission has run. The canonical proof sources and standalone Solution contain no source-level `sorry`, `admit`, or custom axiom declarations. Challenge intentionally contains 40 proof holes. Definitions and theorem signatures are copied independently and checked for exact synchronization.

The independent Python checks passed **10,654 checks**, including **10,488 exact rational checks**. The metadata validates against the official v0.4 JSON schema. The seven-page PDF was compiled and visually inspected. See [verification record](docs/verification.md) for the distinction between these checks and formal certification.

## Reproduce

From this directory:

```sh
python -m pip install -r checks/requirements.txt
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
python checks/static_review.py
python checks/package.py --check
```

Run the example solver:

```sh
python checks/fit_bent.py --kappa 2
```

The solver reports each orientation and the `all_subproblems_converged` and `global_comparison_complete` flags. A failed orientation prevents a complete global comparison. The one-ray support case is handled as an ordinary interval fit. A sample supported on one point is rejected because the nonparametric likelihood is unbounded.

Maintainer: The-Anh Vu-Le. AI-assisted research and source review: GPT-6 Astra Pro through OpenAI ChatGPT. Human review and source-author endorsement are not claimed.
