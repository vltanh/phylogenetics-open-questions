# Symmetrized projection pursuit: a uniform local obstruction

**Partial — `garba2021.3`.** The original question asks for convergence properties
of Garba et al.'s 2021 symmetrized geodesic algorithm. This package establishes an
exact obstruction for its explicit projected-pursuit field and a quantitative
error certificate. A full geometric specialization to the original exact-oracle
algorithm is written out in [the closure argument](docs/CLOSURE_ARGUMENT.md),
with its remaining formalization boundary identified.

## Result

For every `0 < b <= 1/8`, start the two-pair pursuit field at the independent
forest, directed toward pair correlations `(b, 2b)`. Its initial velocity and
covariant acceleration have a **strictly positive determinant**. They cannot be
made collinear by changing the common clock. The obstruction therefore persists
arbitrarily close to the independent forest; it is not a floating-point example.

The proof is the uniform estimate

`b²/2 < 1 + acceleration(b)/velocity(b) < 2b²`.

The package also proves the finite error estimate

`e_j <= D h T exp(L T)`

from local projection-error, Lipschitz-stability, and reference-defect bounds.
This does not assume that the original algorithm already converges.

The connection between full Wald projection and the scalar product projection,
and the smooth local estimates needed to apply this bound, are supplied as a
mathematical extension under review. They are not encoded as completed Lean
matrix/manifold proofs. **The package does not claim a complete formal
counterexample to convergence of the original algorithm.**

## Files

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex): all 16 numbered-result
  targets are matched exactly to the Lean statements.
- [Full closure argument](docs/CLOSURE_ARGUMENT.md): proposed full-space proof,
  external geometric inputs, and remaining formal bridges.
- [Literature and repository audit](docs/LITERATURE.md).
- [Family-wide selection audit](docs/SELECTION.md): priorities and excluded prior work.
- `lean/PursuitJet/`: logarithmic bounds, exact field derivatives, and discrete
  error propagation.
- `lean/palomar/PursuitJet/`: independent Challenge definitions/statements,
  Solution, Comparator configuration, and v0.4 metadata.
- `checks/`: source correspondence, symbolic differentiation, high-precision
  checks, and restricted pair-projection diagnostics.

## Validation

```sh
python3 lean/scripts/sync_targets.py --check
python3 checks/source_audit.py
python3 checks/verify.py
```

The checks cover three independent symbolic identities, 256 high-precision ratio
cases, 128 positive determinants, and five increasing finite meshes compared
with the explicit differential system. The projection diagnostics are restricted
to the two-pair product and do not verify full-space projection.

**Lean is source-reviewed and uncompiled.** The source audit found no ordinary
proof admissions or custom axioms; it did not execute Lean, extract actual axiom
dependencies, run Comparator/NanoDa, or submit to Palomar. Challenge proof holes
are intentional and are replaced by Solution proofs.

When compilation is desired:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/PursuitJet/comparator.json
```

Lean and Mathlib are pinned to `v4.37.0-rc1`. The Palomar project path is
`garba2021.3-symmetrized-convergence/lean`. Run `python3 checks/build_package.py`
from this directory after rebuilding `docs/paper.pdf` to regenerate the
reproducible submission archive. Submission has not been made.

## Attribution and next step

The algorithm and the open convergence question are due to Garba, Nye, Lueg and
Huckemann (2021). Lueg's 2022 dissertation and Lueg et al. (2024) contain later
projection/straightening constructions. Those algorithms are distinguished in
the paper; no new claim is made about them. The general discrete Gronwall
estimate is standard.

The next formal step is the concrete SPD/correlation-manifold projection theorem
in `docs/CLOSURE_ARGUMENT.md`, followed by the uniform Taylor specialization.
The-Anh Vu-Le directed the research; OpenAI Codex (GPT-6 Astra Pro) prepared the proof
and source draft. License: Apache-2.0.
