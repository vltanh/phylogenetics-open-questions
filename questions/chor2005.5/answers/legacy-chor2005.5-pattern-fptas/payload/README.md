# Approximating fixed-tree likelihood with few site patterns

Partial progress on **chor2005.5**, the optimal-edge-length problem on a supplied topology. The original unrestricted exact-complexity question remains open.

For every fixed number of states `r >= 2` and fixed number of fully observed site patterns `k`, this package gives a deterministic FPTAS for **total negative log likelihood** under the symmetric substitution model. The supplied binary topology, taxon count, tree height, and pattern multiplicities are unrestricted. Multiplicities may be binary encoded. The algorithm retains actual feasible branch assignments and jointly approximates their pruning vectors; it does not optimize different branches independently across sites.

The exponent depends on `r*k`. This is a structural approximation result, not a practical-speed claim or an FPT algorithm in `k`. It does not settle unequal rates, mixtures, or missing observations. Identical taxa are kept in their supplied positions; unrestricted-topology duplicate-taxon compression would answer a different problem.

## Contents

- `docs/paper.pdf`, `docs/paper.tex`: six-page manuscript and source.
- `docs/RESEARCH.md`: question selection, prior work, parked approaches, and remaining scope.
- `docs/VERIFICATION.md`: exact verification boundary and paper/Lean correspondence.
- `lean/PatternFPTAS/`: actual model, tree dynamic program, and proof scripts.
- `lean/palomar/PatternFPTAS/`: independent Challenge and Solution, Comparator configuration, and formalization metadata.
- `checks/solver.py`: exact rational tiny-instance reference implementation.
- `checks/verify.py`, `checks/verification.json`: independent probability, coverage, scoring, and rounding checks.
- `SUBMISSION.md`, `submission/`: prepared reproducible submission bundle and manifest.

## Status

The mathematical argument and the source-level paper/Lean correspondence were reviewed by research agents. The exact rational checker passes **38,395 assertions**. Generated definitions and all **15 target theorem statements** match byte for byte, and the Solution is generated from the proof library. The library and Solution contain zero proof admissions or custom axiom declarations. Only the 15 intentional Challenge targets contain holes.

**The Lean draft has not been compiled or kernel checked.** The axiom audit, Comparator, and NanoDa have not run. These are source-reviewed proof scripts, not a claim of machine verification. The package has not been submitted to Palomar. Ordinary bit-cost analysis and the compactness interpretation of the optimum are manuscript arguments; no Lean machine-cost semantics is asserted.

The November 2026 preprint [arXiv:2611.15784](https://arxiv.org/abs/2611.15784) claims an unrestricted CFN PTAS and an obstruction to an unrestricted FPTAS. This package credits that development and claims only the bounded-pattern regime; historical novelty remains subject to full literature review.

## Reproduce the completed checks

From this directory, with Python 3.10 or later and no third-party Python packages:

```sh
python3 checks/verify.py
python3 checks/audit_sources.py
python3 lean/scripts/sync_palomar.py --check
python3 checks/solver.py checks/example.json --coarse-H 2
python3 checks/package.py --check
```

The coarse-grid example exercises the recurrence; it does not claim the requested epsilon guarantee. Omitting `--coarse-H` chooses the theorem's conservative grid, which can be expensive even on tiny inputs. Use `--help` for the accuracy parameter.

For a future Lean verification run, the project root is `lean/`; the toolchain and full dependency manifest are pinned to the reference layout's Lean/Mathlib `v4.37.0-rc1`. These commands are instructions, not checks already performed:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

The project explicitly permits implicit variables (`autoImplicit = true`). Challenge and Solution independently import only Mathlib, use the same copied definitions, and do not import one another or the proof library.

## Guarantee and implementation

With `E` tree edges, choose `H = ceil(12(E+1)/epsilon)`, `B = (E+1)H(floor(log2(rH))+1)`, branch grid `{z/H^2 : H <= z <= H^2}`, and geometric base `H/(H+1)`. Each internal table retains at most `(B+2)^(r*k)` feasible assignments. The root minimizes the exact integer score `sum_j c_j bucket(P_j)`, avoiding logarithms or rational powers with binary-encoded huge exponents. The returned loss is at most `(1+epsilon)` times every positive feasible comparator's loss, hence the optimum.

See the manuscript for the nonnegative pruning induction, parameter-rounding domination, explicit error budget, and bit lengths. `LICENSE` is included so that the extracted archive is standalone.
