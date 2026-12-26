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

## Reproduce verification

```sh
python checks/verify.py
python checks/source_audit.py
python checks/package.py --check
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The pinned build and bundled audit passed. Reproduce the local Comparator check
with the installed Comparator command and `jq`:

```sh
local_config=$(mktemp --suffix=.json)
jq '.enable_nanoda = false' palomar/MaximumKernel/comparator.json > "$local_config"
lake comparator --config="$local_config"
rm "$local_config"
```

That run checked all 12 targets with Lean's default kernel. The shipped
configuration enables NanoDa replay, which remains pending.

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
are outside the Lean targets.
