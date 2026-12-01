# Palomar submission package

**Result status: Claimed (unpublished). The pinned build, twelve independent Lean/NanoDa target comparisons, and 333-declaration whole-library audit pass. Not submitted to Palomar.**

| Field | Value |
| --- | --- |
| Catalogue question | `eriksson2004.5` |
| Project path | Repository: `drafts/eriksson2004.5-binary-viterbi-unbounded/lean`; archive: `eriksson2004.5-binary-viterbi-unbounded/lean` |
| Challenge module | `BinaryViterbi.Challenge` |
| Solution module | `BinaryViterbi.Solution` |
| Target namespace | `BinaryViterbiChallenge` |
| Comparator configuration | `palomar/BinaryViterbi/comparator.json` |
| Metadata | `palomar/BinaryViterbi/formalization.yaml` |
| Targets | Twelve; see [targets.json](targets.json) |
| Lean | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib revision | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| Source license | Apache-2.0 |

The Challenge imports only Mathlib. Its literal definitions of full binary
trees, node labelings, transition counts, real convex hulls, and the explicit
construction are synchronized with the library. Its twelve deliberate `sorry`
placeholders declare the targets. The Solution has the exact same theorem
headers and proves them from the substantive library; no proof-source
admissions or added axioms are present.

The archive includes the paper, all Lean sources and dependency pins,
metadata, comparator and axiom-audit scripts, independent rational-arithmetic
checks and results, package scripts, offline v0.4 schema, research log, and
license. It excludes build intermediates. File timestamps in the ZIP are
fixed so unchanged inputs reproduce the same archive bytes. The paper PDF
itself is a fixed input; recompiling TeX can change its metadata bytes.

## Check and rebuild the archive

From the question directory:

```sh
python3 checks/check_package.py
python3 checks/package.py
python3 checks/check_package.py --archive
```

`MANIFEST.sha256` records every archived payload file. `archive.sha256` records
the ZIP hash. The package checker compares manifest hashes both to the working
files and to the ZIP bytes, and checks for missing or surplus entries.

## Executed formal verification

After extracting, enter the project path and run:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The independent `python3 scripts/sync_challenge_defs.py --check` synchronization
check has already passed. After building, run
[leanprover/comparator](https://github.com/leanprover/comparator) against
`palomar/BinaryViterbi/comparator.json` using its documented CLI. Comparator is
not an added Lake dependency of this project.

The Comparator configuration permits only `propext`, `Quot.sound`, and
`Classical.choice` and requests NanoDa verification. Both kernels accept all twelve independent targets. The whole-library/Solution audit confirms only these dependencies across 333 declarations. See [integration review](../docs/REVIEW.md) for source and statement fidelity, repairs and exact computational checks. No external
Palomar submission has been made.
