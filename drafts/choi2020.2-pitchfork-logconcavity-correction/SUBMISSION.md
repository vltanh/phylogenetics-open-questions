# Palomar submission package

**Status: prepared, not submitted.** The result is a source-answered correction to `choi2020.2`, labelled **Claimed**. The mathematical paper and Lean drafts have been reviewed against one another. Lean elaboration and kernel checking have not been run, as permitted by the requested workflow. Palomar acceptance is not claimed.

## Contents and entry points

`submission.zip` contains this entire directory's source/artifact files, except the archive itself and its outer checksum. It includes the paper PDF and LaTeX, independent checks, pinned Lean project, metadata, Challenge, Solution, Comparator configuration and source manifest. Extract into an empty directory and use `lean/` as the Lean project root.

| Entry | Path |
| --- | --- |
| Challenge module | `lean/palomar/PitchforkCorrection/Challenge.lean` |
| Solution module | `lean/palomar/PitchforkCorrection/Solution.lean` |
| Comparator configuration | `lean/palomar/PitchforkCorrection/comparator.json` |
| Metadata | `lean/palomar/PitchforkCorrection/formalization.yaml` |
| Dependency lock | `lean/lake-manifest.json` |
| Axiom-audit commands | `lean/scripts/Audit.lean` |
| Paper | `docs/paper.pdf` |

The eight targets and exact paper correspondence are listed in the README and metadata. The Challenge imports only Mathlib and contains eight intended holes. The Solution imports the implementation and fills the identically stated targets. The Comparator permits only `propext`, `Quot.sound` and `Classical.choice`, and requests Nanoda. This configuration is an intended check, not evidence that any checker has run.

## Checks completed

- Exact independent enumeration of all 60 YHK and 105 PDA six-leaf growth histories.
- Literal graph counts, connectivity, binary degrees, and agreement between independent edge-cut counts and the local Lean definition.
- Exact joint recurrence calculations through n = 100, with the scope limitation recorded.
- Eight theorem headers and all definitions copied exactly into the Palomar files.
- Static absence of `sorry`, `admit`, `native_decide` and custom axiom declarations in implementation/Solution sources.
- Official formalization.yaml v0.4 schema validation and dependency pin checks.
- Three-page paper typesetting and PDF visual review.
- Deterministic archive and file-checksum verification.

## Commands for later formal checking

The following are supplied for the receiving reviewer and **were not executed**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Run Palomar's current Comparator entry point with the included `comparator.json`; its installation and invocation depend on the receiving Palomar service. The package does not bundle an unpinned external Comparator executable. Check the reported axioms and complete Nanoda execution before changing the status to kernel-verified.

The source metadata is explicit that the generic tree interpretation is background, whereas the finite graph construction and all eight numbered claims are formal targets. Source equation (2) independently supplies the actual six-leaf random-tree laws. No change of definitions is needed to make the conjecture fail.

## Rebuilding the package

From the extracted directory:

```sh
python3 checks/verify.py
python3 checks/audit.py
python3 checks/package.py
python3 checks/package.py --check
```

`checks/MANIFEST.sha256` covers the archive's payload; `submission.sha256` hashes the final archive. The mathematical checker needs Python's standard library. The metadata audit additionally uses PyYAML and jsonschema. Paper rebuilding uses a standard LaTeX installation with the packages listed in `docs/paper.tex`.
