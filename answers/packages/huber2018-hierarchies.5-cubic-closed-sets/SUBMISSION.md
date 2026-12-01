# Palomar submission handoff

**Status: Claimed mathematical result with 14 locally verified Lean targets.**
No external submission has been made.

The directory follows the `fischer2025-perfect.3-fixing-taxon-extremum` layout. The
self-contained Lean project is in `lean/`, with Lean/Mathlib `v4.37.0-rc1` and the reference
project's pinned dependency manifest. Its independent Mathlib-only Challenge and Solution
are in `lean/palomar/ClosedSets/`; the supplied comparator checks fourteen principal targets.
The project metadata uses the official `formalization.yaml` v0.4 format.

Reproduce the already-run non-Lean checks from the question directory:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_targets.py --check
python3 checks/package.py --check
```

Reproduce the build and the bundled axiom audit:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The bundled audit accepted 100 declarations in the canonical library and standalone Solution.
The local Comparator run used Lean's default kernel and accepted all 14 targets. To reproduce
that run with the separately installed `leanprover/comparator` tooling and `jq`, use:

```sh
local_config=$(mktemp --suffix=.json)
jq '.enable_nanoda = false' palomar/ClosedSets/comparator.json > "$local_config"
lake comparator --config="$local_config"
rm "$local_config"
```

The shipped configuration enables NanoDa replay. That replay remains pending.

Read `PROOF_SCOPE.md` before external submission. The finite reduction and query lower bound
are fully scripted. The credited binary SN-tree theorem is an explicit premise of the adapter,
and the Python implementation/complexity analysis is not a kernel-certified refinement.

The submission archive and SHA256 manifests, generated with the accompanying packaging script,
contain the paper, sources, checks, metadata, license, input snapshot and these instructions.
To regenerate the archive after any change, run `python3 checks/package.py` from the question
directory. `SHA256SUMS` lists all source/paper members; `palomar-submission.zip.sha256` gives
the archive digest. The package is prepared for submission; external submission has not occurred.
