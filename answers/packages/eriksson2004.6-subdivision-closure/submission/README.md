# Palomar submission package

**Source-reviewed proof draft; Lean uncompiled; not submitted.**

| Field | Value |
| --- | --- |
| Catalogue question | `eriksson2004.6` |
| Project path | `eriksson2004.6-subdivision-closure/lean` |
| Challenge module | `SubdivisionClosure.Challenge` |
| Solution module | `SubdivisionClosure.Solution` |
| Target namespace | `SubdivisionClosureChallenge` |
| Targets | 18; see [targets.json](targets.json) |
| Comparator config | `palomar/SubdivisionClosure/comparator.json` |
| Metadata | `palomar/SubdivisionClosure/formalization.yaml` |
| Lean | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib revision | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| License | Apache-2.0 |

The Challenge imports only Mathlib. It repeats the definitions of kernels,
uniform approximation, the three spectral classes, literal path sums, trees,
joint laws, and marginal events verbatim from `Defs.lean`. Its 18 deliberate
proof placeholders declare the targets. The Solution has the same theorem
headers and uses the substantive proof library without admissions or added
axioms. Every main paper claim has a declaration map.

The ZIP contains the complete question directory, including the manuscript,
PDF, sources, dependency pins, independent computations and results, metadata,
audit and Comparator files, offline schema, research log, and license. Build
intermediates are excluded. Fixed ZIP timestamps reproduce the archive from
unchanged payload bytes; recompiling the PDF can change PDF metadata bytes.

## Package checks

From the question directory:

```sh
python3 checks/check_package.py
python3 checks/package.py
python3 checks/check_package.py --archive
```

`MANIFEST.sha256` records every payload file. `archive.sha256` records the ZIP
hash. The checker compares the manifest with both the working files and ZIP,
detecting missing, surplus, duplicate, and changed entries. It also validates
statement headers, shared definitions, source admission scans, dependency
pins and root manifest name, and v0.4 metadata.

## Formal gates remaining

From the extracted project path:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The independent `python3 scripts/sync_challenge_defs.py --check` has already
passed. After compilation, run
[leanprover/comparator](https://github.com/leanprover/comparator) against the
provided configuration using its documented CLI and dependencies. It is not
an added dependency of this Lake project.

The configuration requests NanoDa and permits `propext`, `Quot.sound`, and
`Classical.choice`. The audit has not been executed, so no actual used-axiom
list is asserted. Record the build, audit, Comparator, and NanoDa outcomes
before calling this package kernel-verified. No Palomar submission has occurred.
