# Palomar preparation

- Project: `lean/`.
- Independent Challenge: `lean/palomar/BestSplitCuts/Challenge.lean`.
- Standalone Solution: `lean/palomar/BestSplitCuts/Solution.lean`.
- Comparator configuration and v0.4 metadata are adjacent to these modules.
- Manuscript: `docs/paper.tex` and `docs/paper.pdf`.
- Lean: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib: commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, with transitive dependencies pinned in `lean/lake-manifest.json`.

The current interface has 51 targets. The Challenge imports only Mathlib and repeats independent model definitions. Its theorem holes are intentional. The Solution repeats the actual proof scripts in the matching namespace, so separately declared inductive types are not passed off as definitionally equal to library types. A deterministic generator checks both definitions and exact theorem headers against the source library. Neither the library nor the Solution contains admissions or custom axioms.

## Downstream verification

This is a source-reviewed, **uncompiled** proof draft. These commands are supplied for the pinned Palomar environment; they have not been run:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_interfaces.py --check
lake env lake comparator --config=palomar/BestSplitCuts/comparator.json
```

The verification environment must supply Comparator and its normal sandbox. No sandbox bypass or external submission is included. Human source-fidelity and priority review remain outstanding.

The numbered manuscript results have corresponding full statements. NP-completeness uses the cited external Simple Max-Cut theorem and the explicitly proved reduction; complexity classes are not formalized. The additional unweighted count-vector observation and prototype implementation are outside the Lean targets and are labelled accordingly.

## Reproducible archive

From the question directory:

```sh
python3 checks/package.py
python3 checks/package.py --check
sha256sum -c submission.sha256
```

The archive retains this question directory as its root and contains the paper, code, Lean project, independent interfaces, metadata and SHA-256 manifest. Fixed ZIP timestamps make rebuilding deterministic. Build caches, LaTeX intermediates, the archive itself and its checksum are excluded from content members.
