# Prepared Palomar package — Claimed result

The archive `submission.zip` contains this complete question directory, including the
paper, exact checks and receipts, proof modules, independent Palomar Challenge/Solution,
comparator configuration, v0.4 metadata, and Lean/Mathlib pins. `SHA256SUMS` records every
payload file. The archive is reproducible with `python scripts/package.py` and uses fixed
ZIP timestamps.

## Entry points

- Lean project: `lean/`
- Lean toolchain: `leanprover/lean4:v4.37.0-rc1`
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, input tag `v4.37.0-rc1`
- Independent challenge: `lean/palomar/ReversibleGradME/Challenge.lean`
- Standalone full proof: `lean/palomar/ReversibleGradME/Solution.lean`
- Comparator: `lean/palomar/ReversibleGradME/comparator.json`
- Metadata: `lean/palomar/ReversibleGradME/formalization.yaml`
- Future axiom audit source: `lean/scripts/Audit.lean`

Challenge and Solution use the same `ReversibleGradMEChallenge` namespace, canonical
definitions, and public theorem signatures. They must be elaborated independently; neither
imports the other. The library ordering follows the requested Fischer reference layout.
The comparator permits only `propext`, `Quot.sound`, and `Classical.choice`, and requests
NanoDa. Its execution is pending.

## Checks a future submitter must run

The user requested a verified draft without compilation. Accordingly, the package includes
complete proof sources and exact/static verification, but Lean elaboration and kernel replay
remain unexecuted. Before treating this as kernel verified, build the pinned project,
execute `lean/scripts/Audit.lean`, then run the pinned project's official Comparator/NanoDa
workflow using the supplied JSON. Any elaboration errors must be repaired and the paper
correspondence preserved; rerun static checks and rebuild the archive after changes.

No remote submission, source-author endorsement, or Palomar acceptance is claimed. The
label **Claimed** refers to the explicitly stated evaluator improvement, with cubic-time
reverse AD credited as prior work. It is not a claim to have settled every possible
computational improvement asked for in `penn2023.6`.
