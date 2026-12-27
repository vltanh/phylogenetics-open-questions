# Sharp sequential evidence for CFN quartets

Question: **`cavender1978.5`**, Cavender (1978), *Taxonomy with confidence*, p. 277: permit characters to arrive sequentially.

## Result

For the explicit symmetrized two-site quartet contrast, the exact convex hull of the wrong-topology CFN laws is

```
p_plus >= 0, p_plus <= p_minus, 3*p_plus + p_minus <= 1/2.
```

It follows that a nonnegative outcome factor `(e_plus,e_minus,e_zero)` is valid for every wrong topology and every nonnegative CFN edge fidelity exactly when

```
e_zero <= 1,
e_plus + e_minus + 6*e_zero <= 8,
e_minus + e_zero <= 2.
```

The package derives this from the actual independent-edge experiment. It proves arbitrary-history sequential validity and identifies the factors with maximal expected log evidence for every strictly positive genuine alternative. The optimum changes at activity probability `1/4`; above it, activity supplies additional evidence beyond the conditional sign test.

**Scope.** Independent site pairs with the same CFN law within each pair; standard nonnegative edge fidelities; unrooted quartets. No across-site rate mixture, dependent-site, DNA recoding, or arbitrary Markov-model guarantee is asserted. Repeated pairs are iid in the implementation and probability theorem. The closed family includes fidelity 0 and 1; its extreme laws are boundary models. Finite strictly positive branch laws have the same universal factor inequalities by continuity.

## Contents

- `docs/paper.tex`, `docs/paper.pdf`: research manuscript.
- `lean/QuartetEvidence/`: definitions and formal proofs.
- `lean/palomar/QuartetEvidence/`: standalone Challenge/Solution, comparator, and v0.4 metadata.
- `checks/verify.py`: independent symbolic and exact finite-state checks.
- `checks/sequential.py`: exact rational streaming implementation.
- `lean/scripts/check_package.py`: source synchronization, theorem-signature matching, and no-placeholder audit.

## Verification status

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The numbered new results of the manuscript correspond to the Lean targets in `docs/theorem-map.md`. The statistical foundations used by the finite-path recursion are explicit. The executable is independently tested; no end-to-end program-refinement claim is made. Generic sequential-testing machinery, phylogenetic invariants, and basic quartet identities are credited as background. Novelty remains subject to external literature and scientific review.

## Reproduction

```
python checks/verify.py
python lean/scripts/check_package.py
cd docs && pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Reproduce the pinned Lean build and local target audit with `lake build` and `lake env lean scripts/Audit.lean` in `lean/`.

## Archive and submission entry point

See [SUBMISSION.md](SUBMISSION.md) for project paths, reproducible checks and Lean commands.
The complete source package is [submission.zip](submission.zip), with SHA-256 manifests.
The additional review record is [docs/review.md](docs/review.md).
