# Verification and standalone archive

**Mathematical status: Claimed. Formal status: verified locally.**

The complete pinned build, all sixteen original Comparator targets in NanoDa and the default Lean kernel, and the enforcing 154-declaration audit pass. The official formalization.yaml v0.4 schema, source synchronization, independent arithmetic checks and rebuilt paper PDF were checked. See [audit](docs/AUDIT.md) and [verification record](checks/integration-verification.json). No external submission or registry acceptance is claimed.

Download [submission.zip](submission.zip) and its [checksum](submission.zip.sha256). The ZIP contains the question directory, paper, all proof files, checks, license and pinned metadata. [SHA256SUMS](SHA256SUMS) covers every payload file except itself; the external archive checksum also covers that manifest.

```sh
sha256sum -c submission.zip.sha256
python3 checks/build_submission.py --check
cd lean
python3 scripts/sync_targets.py --check
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/FourLeaf/comparator.json
```

`python3 checks/build_submission.py` regenerates the deterministic ZIP and manifests; its check mode verifies actual delivered bytes, hashes, CRCs and fixed metadata. These packaging commands do not reexecute Lean. Within the integrated repository the project is `drafts/dossouolory2019-inducibility.8-four-leaf-branching/lean`; within the extracted standalone archive it is `lean/`. Metadata and configuration are under `palomar/FourLeaf/` relative to that project root. Intentional Challenge holes are excluded from the library and Solution audit.
