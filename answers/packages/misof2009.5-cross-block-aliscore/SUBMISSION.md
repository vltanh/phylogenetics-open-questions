# Palomar handoff

The pinned Lean build passed. All 25 Solution targets passed the axiom audit. The notes below describe the checks at initial draft preparation.
**Status:** Claimed — literature-resolved implementation question; source-reviewed uncompiled formalization draft.

This is a package ready for submission **validation**, not evidence that Palomar has accepted or even received it. The manuscript credits the original ALISCORE and AliGROOVE implementations and makes no research-priority claim.

## Package coordinates

- Question directory: `misof2009.5-cross-block-aliscore`
- Lean project path: `misof2009.5-cross-block-aliscore/lean`
- Challenge module: `CrossBlock.Challenge`
- Solution module: `CrossBlock.Solution`
- Namespace: `CrossBlockChallenge`
- Comparator configuration: `lean/palomar/CrossBlock/comparator.json`
- Metadata: `lean/palomar/CrossBlock/formalization.yaml`
- 25 independent theorem targets; definitions copied exactly from the proof library; Solution replays the same proofs.

## Reproduction and remaining validation

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
python3 checks/package.py --check
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/CrossBlock/comparator.json
```

The first three commands were run locally. The Lean, axiom-audit, and Comparator commands are the remaining validation steps. NanoDa is enabled in the comparator configuration. The submission must use the actual commit or branch chosen by the maintainer; no nonexistent immutable revision is asserted here.

The reproducible `submission.zip` contains the source payload with a SHA-256 manifest. `checks/package.py --check` compares every archived byte with the current source and rejects missing, extra, or stale files. `SUBMISSION.sha256` records the archive digest. Build byproducts and local caches are excluded.
