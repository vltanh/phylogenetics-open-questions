# Palomar handoff

The standalone package passed its pinned Lean build and sandboxed default-kernel
Comparator for all 18 targets. It is prepared for a separate Palomar submission.

- Repository: `vltanh/phylogenetics-open-questions`
- Question directory: `drafts/paralign.4-sharp-band-loss`
- Project path: `drafts/paralign.4-sharp-band-loss/lean`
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

## Reproduce the local build and dependency audit

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Challenge and Solution import only Mathlib and have identical shared definitions
and target headers. Comparator verified the independently exported Solution against
all 18 Challenge declarations. It permitted `propext`, `Quot.sound`, and
`Classical.choice`. The audit independently enforced the same policy across
414 local declarations. The tracked Comparator configuration enables NanoDa.
The local verification used the default Lean kernel.

The repository commit containing the reviewed archive identifies the source revision.
