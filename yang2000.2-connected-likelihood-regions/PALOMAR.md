# Palomar submission package

Status: **prepared, not submitted**. Lean source review is complete; compilation and comparator execution have not been performed.

The archive in `submission/` contains this entire question directory except generated submission outputs and build debris. Its deterministic manifest and archive SHA-256 are recorded alongside it. Use `yang2000.2-connected-likelihood-regions/lean` as the project path.

- Challenge: `MLRegions.Challenge`
- Solution: `MLRegions.Solution`
- Target namespace: `MLRegionsChallenge`
- Comparator: `palomar/MLRegions/comparator.json`
- Formalization metadata: `palomar/MLRegions/formalization.yaml`
- Lean/Mathlib: `v4.37.0-rc1`
- Permitted standard axioms: `propext`, `Classical.choice`, `Quot.sound`
- Target count: 19

The self-contained Challenge and Solution import only Mathlib. They copy the literal definitions and support lemmas; target proofs are omitted only in the Challenge. Definitions and theorem signatures are generated from the proof library. No custom axiom or proof admission occurs in the Solution.

Future kernel verification, once requested, should run the pinned project build, `scripts/Audit.lean`, and the comparator configuration with NanoDa enabled. Those are outstanding validation steps, not prerequisites already passed. The package is ready to upload for review and verification; this session did not submit it to Palomar.
