# Verified standalone package

Catalogue status: Claimed. All seventeen original targets pass the full pinned build, con-ron, NanoDa and the default Lean kernel. The enforcing audit covers 168 public/private declarations with the standard three axioms only. See docs/AUDIT.md for literal source coverage, the completed random-block concentration proof, credited prior work and the formal algorithm boundaries.

The standalone archive submission.zip contains the manuscript/PDF, Lean library, independent Challenge/Solution, comparator metadata, pinned manifest, exact computational checker, official metadata schema and Apache-2.0 license. MANIFEST.sha256 and submission.sha256 record integrity and source parity. No external registry submission or acceptance is claimed.

```sh
python3 checks/package.py --check
python3 checks/verify.py
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/LogDetRate/comparator.json
```

Regenerate the deterministic archive with `python3 checks/package.py`. Check mode verifies packaged source bytes and hashes without repeating Lean. The Lake root is lean/ inside the unpacked directory. The Python implementation is independently checked rather than extracted from Lean.
