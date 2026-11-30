# Palomar submission handoff

**Result status: Claimed. Formal status: source-reviewed Lean draft, uncompiled.** This is a complete review package. No external Palomar submission has occurred.

## Package entry points

- Archive: `palomar-submission.zip`
- Archive checksum: `palomar-submission.sha256`
- Source/member inventory: `SOURCE_MANIFEST.json`
- Extracted project: `bordewich2016-reconstructing.3-binary-ultrametric-deletion/lean`
- Metadata: `palomar/BinaryUltrametricDeletion/formalization.yaml`
- Challenge: `BinaryUltrametricDeletion.Challenge`
- Solution: `BinaryUltrametricDeletion.Solution`
- Comparator configuration: `palomar/BinaryUltrametricDeletion/comparator.json`
- Paper and exact correspondence: `../docs/paper.pdf`, `../docs/PAPER_LEAN_MAP.md`

The project pins Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The official metadata schema snapshot is included for offline validation. There are **37 fixed canonical definitions and 39 matching targets**. The Challenge imports only Mathlib; the Solution imports the proof library. They are independent environments, not modules to import together.

## Completed checks without Lean

From the question directory:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_palomar.py --check
python3 checks/validate_package.py
python3 checks/package.py --check
```

`verify.py` uses the Python standard library. Interface/schema checks require Python 3.11+, PyYAML and jsonschema. The exact finite checks cover all simple graphs on two through five vertices and every associated taxon deletion. Archive rebuilding after intentional changes uses `python3 checks/package.py`; it produces a deterministic ZIP with a source manifest and checksum.

## Subsequent formal verification

The pinned Lean release provides the built-in `lake comparator` command. Its configuration and CLI were checked against the [pinned Lake help source](https://github.com/leanprover/lean4/blob/v4.37.0-rc1/src/lake/Lake/CLI/Help.lean). In a fresh verifier environment with that toolchain, the required dependencies, Linux `bwrap`, and `nanoda_bin` available, run:

```sh
cd lean
lake comparator --config=palomar/BinaryUltrametricDeletion/comparator.json
lake env lean scripts/Audit.lean
```

Comparator builds the independent environments and checks the statement, dependency and kernel conditions. `enable_nanoda: true` in the supplied configuration requests the additional NanoDa check. The enforcing `Audit.lean` separately examines all proof-library and Solution declarations and rejects dependencies beyond `propext`, `Quot.sound`, and `Classical.choice`.

For development after that independent verification attempt, ordinary project compilation is `lake build`. None of these Lean/Lake/Comparator/NanoDa commands was run during preparation; any elaboration problem must be repaired before reporting a kernel-verified formal result.

## Mathematical review priorities

1. Check the original exact-set observation model and the distinction from the 2006 existential-path model.
2. Check the credit to the 2015/2017 paired-point outlier reduction and the precise positive-binary refinement.
3. Follow both solution maps and the unique-largest-distance triple.
4. Review the actual DAG singleton obstruction and the full tree-to-DAG exact-set bridge, including the positive binary degree certificate.
5. Distinguish the finite formal reduction from the paper's cited complexity consequences and explicit UGC hypothesis.

The paper follows the reference layout and can be rebuilt by two ordinary `pdflatex` passes. The preparation environment used the installed pdfTeX engine with a regenerated local format. This only concerns rendering, not the proof status.

No cited authors were contacted, and no author endorsement or independent human peer review is asserted.
