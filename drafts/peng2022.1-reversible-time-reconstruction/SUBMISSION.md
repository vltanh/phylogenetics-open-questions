# Palomar submission handoff

Prepared package for question `peng2022.1`; **not submitted**.

| Field | Value |
|---|---|
| Repository | `vltanh/phylogenetics-open-questions` |
| Question directory | `peng2022.1-reversible-time-reconstruction` |
| Project path | `peng2022.1-reversible-time-reconstruction/lean` |
| Challenge module | `ReversibleTimes.Challenge` |
| Solution module | `ReversibleTimes.Solution` |
| Namespace | `ReversibleTimesChallenge` |
| Comparator config | `palomar/ReversibleTimes/comparator.json` |
| Metadata | `palomar/ReversibleTimes/formalization.yaml` |
| Source targets | 73, copied literally from the library |
| Lean | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |

The coordinating PR supplies the immutable Git revision. Use that exact commit when registering the package. The archive contains the paper, proof sources, independent Challenge/Solution, dependency manifest, metadata, source checks and reproduction instructions. It is a complete draft submission bundle; successful checking remains a required verification step.

## Before submission

From the project root, in an environment with the official Palomar Comparator tooling available:

```sh
lake exe cache get
lake build
python scripts/sync_submission.py --check
lake env lean scripts/Audit.lean > audit-output.txt
python scripts/check_axioms.py audit-output.txt
lake env lake comparator --config=palomar/ReversibleTimes/comparator.json
```

Keep Comparator sandboxing enabled. Both Lean's default kernel and NanoDa are requested by the configuration. Do not mark verification complete unless every command passes. Do not interpret the intended Challenge placeholders as solution proof holes.

The executed checks in this draft are the independent mathematics/source/package checks described in `docs/REVIEW.md`. No compiled, kernel-verified, externally accepted or submitted status is represented by the archive.
