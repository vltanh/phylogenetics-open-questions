# Verified standalone package

Catalogue status: Claimed. All fourteen original targets pass the full pinned build, con-ron, NanoDa and the default Lean kernel. The enforcing audit covers 250 public/private declarations, with the standard three axioms only. See docs/AUDIT.md for literal source coverage, proof-route replacements and the stochastic formalization boundary.

The standalone archive submission.zip contains the complete manuscript/PDF, Lean library, independent Challenge/Solution, comparator metadata, pinned manifest, computational checker, official metadata schema and Apache-2.0 license. MANIFEST.sha256 and submission.sha256 record integrity and source parity. No external registry submission or acceptance is claimed.

```sh
python3 checks/package.py --check
python3 checks/verify.py
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/HigherYule/comparator.json
```

Regenerate the deterministic archive with `python3 checks/package.py`. Check mode verifies packaged source bytes and hashes without repeating Lean. The Lake root is lean/ inside the unpacked directory. The numerical implementation is independently checked rather than extracted from Lean.
