# Palomar submission handoff

**Prepared for submission validation; not submitted.** The original catalogue
question remains **Partial**. The exact UPGMA guide criterion and the finite
distance-only obstruction have complete proof source, reviewed without compilation.

| Item | Location or value |
|---|---|
| Submission `source_dir` | `lean` |
| Lean toolchain | `v4.37.0-rc1` |
| Mathlib revision | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| Challenge module | `GuideTies.Challenge` |
| Solution module | `GuideTies.Solution` |
| Independent namespaces | `GuideTiesChallenge`, `GuideTiesChallenge.Witnesses` |
| Metadata | `lean/palomar/GuideTies/formalization.yaml` |
| Comparator configuration | `lean/palomar/GuideTies/comparator.json` |
| Paper correspondence | `docs/theorem-map.md` |
| Submission archive | `submission.zip` |
| Payload hashes | `payload-manifest.json` |
| Archive hashes | `SHA256SUMS` |

## Contents and scope

The independent Challenge and Solution contain **30 target statements**: 17 guide
and metric-example targets, and 13 profile-path witness targets. They cover all
eight numbered paper claims. The Solution replays the proof source without
importing the completed `GuideTies` proof library. Only the Challenge contains
intentional placeholders.

The main targets are `GuideTiesChallenge.audit_iff_unique` and
`GuideTiesChallenge.Witnesses.no_distance_only_stability_classifier`. The first
characterizes equality of unranked binary UPGMA clade hierarchies across every
legal tie resolution. The second concerns the paper's fully specified binary
alphabet, profile scoring rule and three canonical first-pair guide orientations.
It does not characterize all aligners or all final-MSA behavior.

## Validation status

The proof sources received mathematical and source-level review. The finite
profile certificates use ordinary `decide`; they do not use `native_decide` or
assume numeric optima. Independent Python checks enumerate literal paths and
guide hierarchies. Their reports are distinct from proof verification.

**Lean compilation, kernel checking, executed axiom inspection, Comparator and
NanoDa have not been run.** No Palomar acceptance or external submission is
claimed. From `lean/`, obtain the pinned dependencies and run `lake build`; then
perform the axiom and standard Comparator/NanoDa checks with the supplied
configuration. These are pending submission-validation steps.

The permitted standard axioms are `propext`, `Quot.sound` and `Classical.choice`.
They are expected permissions, not a claimed exact transitive dependency scan.
There are no additional axiom declarations in the proof library or Solution;
the executed dependency inventory remains pending.

## Rebuilding the archive

Run `python checks/package.py` from this question directory. The packager validates
the metadata against the vendored official v0.4 schema, performs static package
checks, and writes the deterministic archive and payload hashes. Archive contents
are relative to the question root; use **`source_dir: lean`** when handing the
unpacked project to the submission workflow. Derived archives and manifests are
excluded from their own payload to avoid recursive hashing.
