# Palomar submission handoff

All ten targets passed the pinned build, axiom audit and default Lean Comparator. NanoDa remains pending.

**Mathematical result: Claimed. Formalization: Partial, kernel-checked.**
The package is prepared for submission; no external Palomar submission has occurred.

This follows the `fischer2025-perfect.3-fixing-taxon-extremum` layout: paper in `docs/`, pinned
Lean project in `lean/`, and Challenge, Solution, Comparator and v0.4 metadata in
`lean/palomar/UniformSampling/`. The Challenge is independent of the solution library, with
its own exact copies of the definitions. The Solution proves the same ten targets through
the canonical proof library and does not import the Challenge.

Run the reproducible checks from this question directory:

```sh
python3 checks/verify.py
python3 lean/scripts/check_sources.py
python3 checks/package.py --check
```

To rebuild the archive after any change, run `python3 checks/package.py`. The archive contains
the paper, program, proof sources, metadata, source-question snapshot, checks and documentation.
`SHA256SUMS` lists its source/paper members; `palomar-submission.zip.sha256` gives the archive digest.

Reproduce the kernel checks from the pinned Lean project.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/UniformSampling/comparator.json
```

Comparator requires the separately installed `leanprover/comparator` tooling. Use a temporary
configuration with NanoDa disabled to reproduce local default Lean replay. The inspected
proofs use only standard Lean axioms.

Read `PROOF_SCOPE.md` and `PRIOR_WORK.md` before submission. The record-counting and probability
layer has complete proof scripts. The published literal-word/decorated-network bijection,
the graph implementation and the complexity analysis are explicit mathematical/prose boundaries.
The main topology sampler is not an unconditional Lean theorem in this project. Intentional
Challenge holes are distinct from the admission-free canonical and Solution sources.
