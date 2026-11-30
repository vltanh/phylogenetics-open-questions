# Palomar submission package

**Status: Claimed result; source-reviewed, uncompiled conditional Lean draft.**
No submission has been sent. The archive is a review-ready handoff containing
the manuscript, independent problem interface, proposed proofs, pinned
dependencies, executable audit and exact checker.

## Files and entry points

- `lean/palomar/TBRAdjacency/Challenge.lean`: independent definitions and 24
  theorem targets; imports only Mathlib. The 24 intentional theorem holes are
  not part of the proposed proof.
- `lean/palomar/TBRAdjacency/Solution.lean`: exact signatures proved from the
  library; imports no Challenge and contains no holes.
- `lean/palomar/TBRAdjacency/comparator.json`: all 24 theorem names; only
  `propext`, `Quot.sound` and `Classical.choice` are permitted; NanoDa enabled.
- `lean/palomar/TBRAdjacency/formalization.yaml`: official v0.4 metadata,
  manuscript-to-Lean map, source credit, formal boundary and review status.
- `lean/lakefile.toml`, `lean/lean-toolchain`, `lean/lake-manifest.json`: pinned
  Lean/Mathlib project matching the repository reference layout.
- `lean/scripts/Audit.lean`: executable dependency/axiom audit, currently unrun.

The main target is
`TBRAdjacencyChallenge.rooted_tbr_adjacency` (paper Theorem 6.2). It includes
the published split and SPR certificates and the rank-one graph model as
explicit hypotheses; the ordinary unrooted-graph reduction is in the paper.
That conditional scope must be preserved in the submission description.

## Completed checks

The rational checker, interface synchronization/static audit, v0.4 schema
validation and PDF build/visual review have passed. See
`../docs/VERIFICATION.md` for counts and scope. The archive's content manifest
lists SHA-256 digests of its source and manuscript payload.

## Executable checks remaining

From `lean/`, a reviewer with the pinned toolchain can run:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Then run the current Palomar Comparator with the included `comparator.json`
and its NanoDa setting. The package intentionally gives the configuration
instead of inventing an unverified service-specific submission command.
Compiler or dependency changes must be resolved before claiming executable
verification. The user explicitly requested a draft without requiring
compilation; these steps have therefore not been run in this delivery.

## Attribution

Prepared for `vltanh/phylogenetics-open-questions`, one question directory per
PR, on branch `research/distance-haws2011-tbr-bme-20261129`. The manuscript
credits Haws–Hodge–Yoshida's published SPR theorem and Forcey–Keefe–Sands's split
result. Only the TBR extension and broader profile criterion are claimed new.
No author of the source papers has been contacted or represented as endorsing
the result. The proof and packaging were written with AI assistance and remain
subject to mathematical and formal review.
