# Palomar handoff: `billera2001.2`

**Overall status: Partial.** Claimed exact BHV mean theorem for complete-multipartite observed conflict components; general geometric-consensus question remains open. **Lean source-reviewed, uncompiled.** No external submission has been made.

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`. `lean/ConsensusCliques/*.lean` contains the finite algebra and conditional generic-metric proof drafts. The independent `palomar/ConsensusCliques/Challenge.lean` has 28 intentionally open theorem targets. `Solution.lean` independently replays the canonical definitions and proof source, imports only Mathlib and does not import Challenge or canonical modules. `comparator.json` contains exact target names and only permitted standard axioms. `formalization.yaml` uses v0.4 and discloses the formal geometry boundary in `PROOF_MAP.md`.

A deterministic archive `submission.zip` contains the paper/PDF, audit, source code, checks, full pinned Lean sources, Challenge/Solution, comparator and metadata, with `MANIFEST.sha256` and an external archive hash.

Run from the question directory:

```sh
python -m pip install -r checks/requirements.txt
python checks/verify.py
python checks/verify_multi.py
python lean/scripts/sync_palomar.py --check
python checks/package_check.py
```

A later validator (not done here) must run the pinned Lean/Mathlib build, the `scripts/Audit.lean` dependency and axiom audit and Palomar Comparator/NanoDa, then resolve all elaboration errors and recheck correspondence. Successful source-alignment checks do **not** imply that the Lean kernel accepts the proofs.

Authors: AI-assisted draft under the user's research direction. No external peer-review, mathematical priority certification, or Palomar submission claimed.
