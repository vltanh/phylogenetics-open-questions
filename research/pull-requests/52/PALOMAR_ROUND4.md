# Palomar packages: fourth hardness batch

Each archive contains the complete question directory: manuscript PDF and
TeX, Lean sources, pinned dependency manifest, independent Challenge and
Solution, Comparator configuration, v0.4 metadata, source notes, executable
checks, reproduction instructions, license, and source checksums.

| Question | Lean project | Targets | Source archive |
| --- | --- | ---: | --- |
| `ravi1998.2` | `ravi1998.2-small-subset-median-barrier/lean` | 14 | [source.tar.gz](ravi1998.2-small-subset-median-barrier/submission/source.tar.gz) |
| `tazehkand2012.4` | `tazehkand2012.4-fasttree-approximation/lean` | 32 | [source.tar.gz](tazehkand2012.4-fasttree-approximation/submission/source.tar.gz) |
| `li2014.3` | `li2014.3-minimal-shared-clusters/lean` | 24 | [source.tar.gz](li2014.3-minimal-shared-clusters/submission/source.tar.gz) |

These are prepared submission packages with **source-reviewed, uncompiled**
proof drafts. No external submission has been made. The supplied proof
modules and Solutions contain no admissions or custom axioms. Challenge
holes are intentional; they are the independent statement interfaces.

## Formal replay

The toolchain is Lean `v4.37.0-rc1`, with Mathlib pinned to
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. After extraction, enter a package's
`lean/` directory and use the appropriate namespace (`MedianBarrier`,
`FastTree`, or `SharedClusters`):

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/MedianBarrier/comparator.json
```

These commands have not been run. The Comparator configurations request
NanoDa and permit only `propext`, `Quot.sound`, and `Classical.choice`;
configuration is not evidence of an executed audit.

## Archive reproduction

From the repository root:

```sh
python3 checks/package_hardness_round4.py
python3 checks/package_hardness_round4.py --verify
```

Archives use canonical file order and fixed timestamps. Verification compares
every member with its source bytes and checks both the source manifest and
archive digest. Archives exclude themselves, build outputs, Python caches,
and TeX intermediates. The integration checker and detailed verification
receipt are linked from [HARDNESS_ROUND4.md](HARDNESS_ROUND4.md).
