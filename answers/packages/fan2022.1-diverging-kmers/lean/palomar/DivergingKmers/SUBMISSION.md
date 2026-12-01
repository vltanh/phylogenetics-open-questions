# Prepared Palomar source package

Research status **Claimed**. The pinned build, axiom audit and default-kernel Comparator accepted all 15 targets.

- Project root: `fan2022.1-diverging-kmers/lean`.
- Lean toolchain: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib commit: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- Challenge: `DivergingKmers.Challenge`.
- Solution: `DivergingKmers.Solution`.
- Comparator: `palomar/DivergingKmers/comparator.json`.
- Fifteen targets, enumerated in the comparator and `scripts/targets.json`.

The independent Challenge imports only Mathlib. Its core definitions, estimator
functions, and finite probability laws are copied exactly from the proof library.
The elementary nonnegativity/normalization proofs needed to define `pairIID`,
`uniformWordLaw`, and `pushLaw` are included; no moment, covariance, decoder,
statistical risk, or convergence conclusion is assumed. Its fifteen deliberate
placeholders are the targets to be solved. The Solution imports the proof library
and never imports the Challenge.

The proof modules and Solution contain no placeholders, custom axioms,
`native_decide`, or `unsafe`. The compiled audits found only standard axioms. NanoDa replay remains pending.

```sh
python scripts/check_alignment.py
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/DivergingKmers/comparator.json
```

The first command checks textual fidelity. The remaining commands reproduce the build, axiom audit and Comparator validation. The pinned Lake manifest supplies dependencies.
No file from another question directory is needed.

The finite sampling model is specified by its explicit full-word marginal laws.
The main target proves the risk of the actual count-only decoder under those
laws, with the probability cap at one. The convergence targets prove both
vanishing of the exact displayed budget for every diverging word length and
vanishing of actual simultaneous failure probability. The source CFN graph
interpretation, conversion of correlations to a tree metric/topology, and the
published fixed-word-length impossibility theorem remain cited background; they
are neither asserted as new results nor inserted as Lean axioms. See
`COVERAGE.md` and the paper's formal-scope section.
