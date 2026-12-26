# denton2012.3 — alignment likelihood as weighted common supersequence

## Result and status

For stationary equal-input/F81 substitutions with gaps treated as missing, fixed equilibrium composition π, and zero branch lengths allowed, optimizing over every alignment on **any prescribed tree** gives exactly

```text
max { product of π(letter) over z : every input string is a subsequence of z }.
```

The optimum is attained by an explicit monotypic alignment at all shared edge lengths zero. Every topology therefore has the same global optimum. This remains true with separate branch parameters at each column occurrence, arbitrary finite cut mixtures, and joint composition fitting over any common allowed set. With strictly positive branch lengths and no positive lower bound, the same statement concerns the supremum.

For uniform r-state composition the value is r^(-SCS length). The exact threshold equivalence transfers binary-SCS NP-completeness to this alignment objective, including a prescribed topology. Full equality certificates distinguish per-column parameters from shared parameters. An exact K80 example shows that arbitrary reversible models lie outside the characterization.

**This is an advance on denton2012.3, not a universal solution of biological homology.** Denton and Wheeler's original qualitative TIA pathology is credited. The proposed new contribution is the all-input weighted global value, constructive equivalence, full finite equality characterization and exact hardness transfer. The weighted optimum need not have minimum length.

The Lean development is a **source-reviewed, uncompiled draft**. Forty independent target statements have complete proof scripts without admissions in the library or Solution. No Lean elaboration, kernel replay, compiled axiom audit or Palomar Comparator run is claimed. Challenge placeholders are intentional benchmark holes. See [COVERAGE.md](COVERAGE.md), [VERIFICATION.md](VERIFICATION.md) and [RESEARCH.md](RESEARCH.md).

## Contents

- `docs/paper.tex`, `docs/paper.pdf`: complete six-page mathematical draft and sources.
- `lean/TrivialAlignment/`: actual finite partition probability, subsequence constructions, finite maximum, indexed likelihood and equality proofs.
- `lean/palomar/TrivialAlignment/`: independent Challenge, matching Solution, Comparator configuration, definition inventory and official v0.4 metadata.
- `checks/solve.py`: exact rational weighted-common-supersequence reference solver.
- `checks/verify.py`, `partition.py`, `combinatorics.py`: independent model and exhaustive finite checks.
- `submission.zip`, `submission.sha256`, `MANIFEST.sha256`: deterministic complete submission packet and integrity hashes.

## Reproduce without compiling Lean

From this directory:

```bash
python -m pip install -r checks/requirements.txt
python checks/verify.py
python checks/partition.py
python checks/combinatorics.py
python checks/source_check.py
python checks/package.py --check
python checks/solve.py checks/example.json
```

The solver uses rational arithmetic and the established prefix-position dynamic program. Its state space is at most the product of (input length + 1), so it is a small-instance reference implementation, not a polynomial-time solution to the hard problem. Input JSON contains `sequences` and a positive normalized `composition`; rational strings preserve exactness. The output includes a common word, realizing alignment, exact optimum and state counts.

The bundled example is `AAC`, `CAA` with π(A)=3/4 and π(C)=1/4. It returns `AACAA` with likelihood 81/1024. The shortest common word `CAAC` has length four and weight 9/256, smaller than the length-five weighted optimum.

## Future formal replay and submission

The project pins Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, following the reference directory. The lockfile pins transitive dependencies. In a suitable installed toolchain, a reviewer may run `lake build` and the optional `lean/scripts/Audit.lean` through Lake; these steps were not run here. The strict audit imports the library and Solution, never Challenge. Comparator permits only `propext`, `Quot.sound` and `Classical.choice`; `definition_names` is empty because concrete definitions are not holes.

The ZIP contains the full one-question directory and is ready for Palomar intake and subsequent compilation/review. No external submission, source-author endorsement or acceptance is asserted.
