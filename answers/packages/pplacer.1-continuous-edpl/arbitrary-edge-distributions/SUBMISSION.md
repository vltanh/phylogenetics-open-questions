# Review packet

The original EDPL integration proposal is answered by the published spread-placement framework and pair-distance identity in Evans and Matsen (2012), Section 1.2 and Equation (6). Our edge-wise mean/Gini correction, sharp information bounds and arbitrary-representative certificate remain Claimed. See docs/VERIFICATION.md for the source derivation and exact formal boundary.

Run `python3 checks/verify.py`, `python3 lean/scripts/sync_challenge.py --check`, then the pinned `lake build`, `lake env lean -j1 scripts/Audit.lean` and `lake env lake comparator --config=palomar/EdgeSpread/comparator.json` from lean/. All 15 targets and both independent kernels passed on December 1, 2026; the whole-library audit checks 66 declarations.

`python3 checks/build_submission.py` rebuilds the deterministic standalone ZIP. `--check` verifies source parity, member hashes and CRCs. The builder packages existing files; it does not run Lean or submit anything externally.
