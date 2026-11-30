# Palomar submission handoff

**Result:** Claimed. **Question:** `habib2024.6`.

The archive contains the complete pinned project, draft paper, metadata,
proof sources, independent interfaces, computational checks and audit records.
It is prepared for submission; no external submission has been made.

## Project and targets

- Project path after unpacking: `lean`.
- Lean: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` (manifest pins transitive dependencies).
- Challenge: `MaximumKernel.Challenge`.
- Solution: `MaximumKernel.Solution`.
- Namespace: `MaximumKernelChallenge`.
- Twelve target statements, including exact budget/optimum preservation and
  the common-outgroup decision reduction.

The Challenge imports only Mathlib. The Solution independently contains the
same definitions and reviewed proofs under the Challenge namespace; it does
not import the Challenge. `sync_challenge_defs.py --check` verifies exact
snapshots, including structure declarations, instead of presuming separately
declared structures are definitionally identical.

## Verification commands for a downstream reviewer

```sh
python checks/verify.py
python checks/source_audit.py
python checks/package.py --check
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/MaximumKernel/comparator.json
```

The last four commands have **not** been run. Comparator/NanoDa require their
usual sandbox support. The Challenge contains intentional statement holes;
the library and Solution contain none. The axiom audit enforces the standard
`propext`, `Classical.choice`, `Quot.sound` allowlist when run.

Rebuild the paper with two `pdflatex -interaction=nonstopmode -halt-on-error
paper.tex` passes in `docs`. Rebuild the interfaces with
`python lean/scripts/sync_challenge_defs.py`, then run the source audit and
`python checks/package.py`. The deterministic ZIP has fixed timestamps;
`MANIFEST.json` covers every source byte and `SHA256SUMS` covers the archive.

## Formal boundary

All numbered combinatorial results use literal hierarchy/split operations and
are mapped in the paper. Tree representation/refinement, published rooted
AST-LR hardness and the corrected rooted parameterized algorithm are credited
background. Complexity classes and execution of the Python reference solver
are not Lean targets. Source review is not compilation or kernel verification.
