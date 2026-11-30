# Palomar handoff

**Result status: Claimed. Lean source-reviewed and uncompiled.** This is a reviewable submission package, not an assertion that an external submission or kernel verification has occurred.

The standard adjacency-list form of `gusfield2004-optimal.1` is **answered in the literature**. The new formal targets concern literal sparse graph families and entry-query bounds. The paper carefully distinguishes the two input models.

## Entry points

- Archive: `palomar-submission.zip`
- Archive integrity: `palomar-submission.zip.sha256`
- Member integrity: `MANIFEST.sha256`
- Project path after extraction: `gusfield2004-optimal.1-biconvex-input-models/lean`
- Metadata: `palomar/BiconvexInput/formalization.yaml`
- Challenge module: `BiconvexInput.Challenge`
- Solution module: `BiconvexInput.Solution`
- Comparator configuration: `palomar/BiconvexInput/comparator.json`
- Paper: `../docs/paper.pdf`
- Ten target names are enumerated in the Comparator configuration and metadata.

The Challenge imports only Mathlib and carries its own exact copy of the definitions. The Solution imports the proof library and restates the Challenge signatures. The two modules are independent and must not be imported together.

## Checks already possible without Lean compilation

```sh
python3 checks/verify.py
python3 lean/scripts/sync_interfaces.py --check
python3 checks/check_package.py
```

`check_package.py` requires `PyYAML` and `jsonschema`; `verify.py` uses only the Python standard library. The checked official v0.4 schema is included for offline metadata validation. Rebuild the archive after intentional source changes with `python3 checks/build_package.py`.

## Subsequent reviewer commands

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/BiconvexInput/comparator.json
```

These commands have not been run here. The reviewer needs the pinned Lean toolchain, dependencies and a Comparator installation. Comparator enables NanoDa in the supplied configuration. The enforcing axiom audit rejects any nonstandard dependency, including an accidental admission.

Ordinary LaTeX installations can rebuild the manuscript with two `pdflatex` passes. The build in this workspace used the installed pdfTeX engine with a locally regenerated format; this affects rendering only, not the source or formal proof status.

## Review priorities

1. Check the literal graph and oracle scope in the paper and `Defs.lean`.
2. Compare each proof with `docs/PAPER_LEAN_MAP.md`, especially the finite-randomness restriction and baseline-path coupling.
3. Compile and run the axiom and Comparator checks; repair any elaboration issue before calling the Lean result kernel verified.
4. Independently assess publication priority. The positive algorithms and the indistinguishability technique are explicitly credited; no major new reconstruction algorithm is claimed.

No messages were sent to source authors, and no Palomar submission was made.
