# Palomar packages: third hardness batch

Each archive contains the complete question directory: manuscript PDF and TeX,
Lean project, dependency manifest, theorem-free definitions, Challenge and
Solution, Comparator configuration, v0.4 metadata, computational checks,
reproduction instructions, license, and source checksums.

| Question | Project path | Targets | Source archive |
| --- | --- | ---: | --- |
| `pevzner1992.2` | `pevzner1992.2-one-letter-star-hardness/lean` | 11 | [source.tar.gz](pevzner1992.2-one-letter-star-hardness/submission/source.tar.gz) |
| `jansson2012-complexity.6` | `jansson2012-complexity.6-common-outgroup/lean` | 22 | [source.tar.gz](jansson2012-complexity.6-common-outgroup/submission/source.tar.gz) |
| `wawerka2021.2`, repeated as `wawerka2022.2` | `wawerka2021.2-switching-pruning/lean` | 17 | [source.tar.gz](wawerka2021.2-switching-pruning/submission/source.tar.gz) |

The metadata and independent statement interfaces have been checked. All
50 targets are **source-reviewed, uncompiled drafts**. The packages are prepared
for submission and subsequent formal replay; no external submission or
Palomar acceptance is claimed. The intentional Challenge holes are separate
from the supplied proof modules and Solutions, which contain no admissions
or custom axioms.

## Replay

The toolchain is Lean `v4.37.0-rc1`, with Mathlib pinned to
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. After extracting an archive, enter its
`lean/` project directory and run the following, substituting the appropriate
namespace (`StarGuide`, `CommonOutgroup`, or `SwitchingPruning`):

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/StarGuide/comparator.json
```

These commands have not been run. The Comparator configuration requests
NanoDa and permits only the standard axioms `propext`, `Quot.sound`, and
`Classical.choice`; this configuration is not an executed axiom audit.

## Reproduce the archives

From the repository root:

```sh
python3 checks/package_hardness_round3.py
python3 checks/package_hardness_round3.py --verify
```

Archives use fixed timestamps and canonical file ordering. The verifier
compares every archived file with the source bytes and checks both the source
manifest and archive digest. The archive does not contain itself. Lean build
outputs, Python caches, and TeX intermediates are excluded.
