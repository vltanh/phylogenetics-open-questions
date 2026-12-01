# Palomar submission handoff

Prepared package for `sanderson2020.1`; **not submitted**. Overall question status is **Partial**, with a complete theorem for the specified linked rooted-MSC observation families.

| Field | Value |
|---|---|
| Repository | `vltanh/phylogenetics-open-questions` |
| Question directory | `sanderson2020.1-linked-msc-terraces` |
| Project path | `sanderson2020.1-linked-msc-terraces/lean` |
| Challenge | `LinkedTerraces.Challenge` |
| Solution | `LinkedTerraces.Solution` |
| Namespace | `LinkedTerracesChallenge` |
| Comparator config | `palomar/LinkedTerraces/comparator.json` |
| Metadata | `palomar/LinkedTerraces/formalization.yaml` |
| Targets | 71, copied literally from the modular library |
| Lean | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |

The coordinating PR will provide an immutable commit to use when registering this package. The standalone archive includes the paper, library, independent Challenge/Solution, official metadata schemas, dependency lock, exact checker, license, and reproduction instructions.

## Required verification before submission

These commands are supplied for the later verification environment; they have **not** been executed in this draft:

```sh
lake exe cache get
lake build
python scripts/sync_submission.py --check
lake env lean scripts/Audit.lean > audit-output.txt
python scripts/check_axioms.py audit-output.txt
lake env lake comparator --config=palomar/LinkedTerraces/comparator.json
```

Keep Comparator sandboxing enabled. The configuration requests both the default kernel and NanoDa. The audit rejects every axiom dependency outside `propext`, `Classical.choice`, and `Quot.sound`; it does not merely print dependencies. Intentional Challenge placeholders are separate from the admission-free Solution.

The completed checks are mathematical/source/package checks described in `docs/REVIEW.md`. Do not mark this package kernel-verified, accepted, or submitted unless the remaining commands and external submission actually succeed.
