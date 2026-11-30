# Palomar submission package

**Mathematical status: Claimed. Formal status: source-reviewed, uncompiled draft.**

## Download and extract

Download [submission.zip](submission.zip) and its [checksum](submission.zip.sha256). The ZIP contains this question directory, with the complete Lean project in `lean/`. The [payload manifest](SHA256SUMS) covers every payload file other than itself.

```sh
sha256sum -c submission.zip.sha256
python3 -m zipfile -e submission.zip extracted
cd extracted/erdos2019-all.2-linear-cfi-counterexamples
sha256sum -c SHA256SUMS
cd lean
```

From the original or extracted question directory, `python3 checks/build_submission.py` regenerates the archive and manifests. `python3 checks/build_submission.py --check` verifies the existing archive without writing. The builder fixes timestamps and permissions and checks exact bytes, SHA-256 hashes and every ZIP CRC.

## Inputs

- Project root: `erdos2019-all.2-linear-cfi-counterexamples/lean`
- Metadata: `palomar/LinearCFI/formalization.yaml`
- Comparator: `palomar/LinearCFI/comparator.json`
- Challenge/Solution namespace: `LinearCFIChallenge`
- Exact theorem targets: **15**

The Challenge imports only Mathlib and independently defines the same literal graph/card models. The Solution imports the proof library. The synchronization script compares primitive definitions and complete theorem signatures as text. Only the Challenge contains intentional holes.

## Pending execution gates

Run within `lean/` before external submission:

1. `python3 scripts/sync_targets.py --check`
2. `lake exe cache get` and `lake build`
3. `lake env lean scripts/Audit.lean`
4. `lake env lake comparator --config=palomar/LinearCFI/comparator.json`
5. Validate `palomar/LinearCFI/formalization.yaml` against the official v0.4 schema.

Review the executed axiom results against `propext`, `Quot.sound`, `Classical.choice`. No proof-library or Solution hole or added axiom is permitted. If elaboration requires repairs, resynchronize and review the paper's theorem map before submission.

No build, elaboration, kernel verification, axiom-audit execution, Comparator, NanoDa, external submission, registry acceptance or independent peer review is claimed by this package.
