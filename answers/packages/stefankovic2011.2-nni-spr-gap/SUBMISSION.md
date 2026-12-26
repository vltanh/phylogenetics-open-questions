# Standalone Palomar source

The archive includes the manuscript, the exact Python checks, and the pinned Lake project. Verify it with `sha256sum -c submission.zip.sha256` and rebuild it with `python -B checks/build_submission.py`. The manifest records the payload digests. Run `python -B checks/verify.py --pure-limit 9` for the complete census and `python -B checks/verify_independent.py` for direct graph and cut checks.

The Lean toolchain is `leanprover/lean4:v4.37.0-rc1`. Mathlib is pinned at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`. The [Comparator configuration](lean/palomar/NNISPRGap/comparator.json) lists the registered declarations and permitted axioms.

Lean proves the five-leaf trap and SPR exits, weight transfer from score and log-weight error bounds, stationary escape and total variation bounds, heat-bath selection probabilities, and the finite-chain drift and hitting estimates. The manuscript proves the pendant-clade lift, fixed-rate JC mixture expansion, empirical concentration and prior integration, and applies the finite-chain estimates to the topology posterior. The exact expansion statement is recorded as the proposition `NNISPRGap.jcMixtureExpansionStatement`.
