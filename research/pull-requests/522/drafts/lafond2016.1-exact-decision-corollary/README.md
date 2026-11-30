# lafond2016.1 — exact DL SuperGeneTree decision

**Claimed (dependent)** — complete mathematical answer conditional on the correctness of prior repository PR [#238](https://github.com/vltanh/phylogenetics-open-questions/pull/238), which already establishes a stronger result. No separate novelty claim.

The new corollaries isolate the exact k-colorability threshold, an optimal-cost interval recovering the chromatic number, and optimal coloring extraction. See [paper](docs/paper.md) and [selection audit](docs/selection-audit.md).

## Layout and verification

- docs/paper.md: complete draft manuscript and proof-to-source mapping.
- lean/MinSGTDecision/Main.lean: three new proof scripts.
- lean/MinSGTGap/: byte-for-byte vendored dependency from the existing lafond2016.2 draft (13 modules).
- lean/palomar/MinSGTDecision/: matching Challenge/Solution, Comparator configuration, registry metadata.
- lean/scripts/Audit.lean: prints theorem axioms when compiled.
- checks/check_window.py: exact arithmetic diagnostic.

To reproduce, run the Python checker, then from lean/ run `lake update`, `lake exe cache get`, `lake build`, `lake build Palomar`, and `lake env lean scripts/Audit.lean`. Challenge intentionally has three sorrys; the new library and Solution have none. Palomar project is lean/, with pinned toolchain and included dependencies except Mathlib. Run Comparator in a compatible host using the included configuration after building. No compiler, kernel, metadata schema validator or Comparator was executed here. No submission or acceptance claimed.

The full NP-completeness consequence relies on classical complexity background and the earlier concrete reduction; see Section 5 of the paper. The inherited proof is not independently certified. Draft PDF not rendered; Markdown manuscript supplied.
