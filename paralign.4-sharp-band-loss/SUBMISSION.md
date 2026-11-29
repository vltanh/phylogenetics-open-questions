# Palomar handoff

The package is prepared for validation and submission. It has **not** been sent
to Palomar. Lean compilation and kernel/Comparator validation remain pending.

- Repository: `vltanh/phylogenetics-open-questions`
- Question directory: `paralign.4-sharp-band-loss`
- Project path: `paralign.4-sharp-band-loss/lean`
- Challenge module: `BandLoss.Challenge`
- Solution module: `BandLoss.Solution`
- Configuration: `lean/palomar/BandLoss/comparator.json`
- Metadata: `lean/palomar/BandLoss/formalization.yaml`
- Targets: 18; names and paper correspondence are in `lean/scripts/targets.json`.
- Reviewable sources: paper, independent Challenge, full proof replay Solution,
  proof library, executable independent checks, research and verification records.

## Source and artifact integrity

`submission.zip` contains the directory's source deliverables and manuscript.
`PAYLOAD_SHA256.json` records each member's SHA-256; `submission.sha256` records the
archive's SHA-256. The ZIP uses fixed timestamps for reproducibility. Rebuild and
verify with:

```sh
python lean/scripts/sync_challenge.py --check
python checks/package.py
python checks/package.py --check
```

The package deliberately excludes transient TeX files, Python bytecode, `.lake`
build caches and the archive itself. If review notes are added or sources change,
rebuild the archive and its manifests before using it.

## Outstanding formal validation

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/BandLoss/comparator.json
```

Inspect the actual axiom output and repair any elaboration issue before claiming
kernel verification. Both Challenge and Solution import only Mathlib, with
identical definitions and target headers. The only deliberate admissions are the
Challenge's 18 target holes. Comparator's permitted axioms are `propext`,
`Quot.sound`, and `Classical.choice`; NanoDa is enabled in configuration but has
not been run.

The repository commit containing the reviewed archive supplies the immutable
source revision. The PR description records that revision after the push.
