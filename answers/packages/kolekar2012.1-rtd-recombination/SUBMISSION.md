# Palomar submission package

Prepared for review; no external submission or acceptance has occurred.

## Coordinates

- Project directory: `kolekar2012.1-rtd-recombination/lean`
- Challenge: `palomar/RTDMosaic/Challenge.lean`
- Solution: `palomar/RTDMosaic/Solution.lean`
- Comparator configuration: `palomar/RTDMosaic/comparator.json`
- Metadata: `palomar/RTDMosaic/formalization.yaml`
- Targets: 22
- Toolchain and Mathlib: `v4.37.0-rc1`, pinned manifest included
- Archive: `submission.zip`; checksum: `submission.zip.sha256`

The independent Challenge imports only Mathlib and copies all canonical definitions in namespace `RTDMosaic`. The Solution imports the proof library, uses the same canonical namespace, and repeats the target statements in `RTDMosaicChallenge`. It never imports the Challenge. This is the same separation as the requested reference layout.

## Source review and future execution

```sh
python3 lean/scripts/sync_challenge_defs.py --check
python3 checks/verify.py
python3 checks/package.py --check
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/RTDMosaic/comparator.json
```

The last four commands have not been run. A submission reviewer must elaborate the drafts, resolve any elaboration errors, run the axiom audit, and execute Comparator/NanoDa before interpreting the source as a kernel certificate. No sandbox bypass or acceptance claim is made.

The complete mathematical statements and limitations are in the manuscript. The Python prototype uses the same moment identities but is not formally extracted or verified code. Catalogue status remains **Partial**.
