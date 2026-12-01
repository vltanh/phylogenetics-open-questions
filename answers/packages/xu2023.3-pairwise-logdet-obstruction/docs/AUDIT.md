# Pinned compilation repair and verification

Catalogue status remains **Partial**. Population pairwise JC collisions for nonclock fixed-edge displayed-tree networks without coalescence; distance sets and the other network/coalescent models remain open.

The original manuscript and PDF are byte-identical to the imported PR. Their source-creation verification wording predates this repair. No published/literature solution, complete answer to the broad catalogue question, extracted implementation or external registry acceptance is claimed.

## Checked result

The unchanged Lean 4.37.0-rc1 and Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 pins build successfully. All **25 original Comparator targets** pass the target axiom audit and con-ron, NanoDa and Lean kernels. Con-ron accepts 17,114 exported declarations with `--verified`. The enforcing complete-library audit covers **211 public/private declarations**, including helpers and Solution, and permits only propext, Classical.choice and Quot.sound.

## Faithful repair

Graph predicates are unfolded and outer conjunctions split before kernel finite reflection. Algebra proofs expose positive conjuncts and normalize literal Fin indices. Pre-existing noncomputability repairs are preserved; Challenge now copies Defs exactly.

All **75 original theorem/lemma type headers**, including independent Challenge/Solution snapshots, remain byte-identical. The original Comparator target list/configuration, toolchain, manifest and Lake configuration are byte-identical. Definition equations and computational models are preserved. [Source fidelity](../checks/source-fidelity.json) records raw-original and repaired file hashes; the original archive stays untouched. Extra compatibility definitions/instances and proof helpers are audited, not new assumptions.

## Reproduce

From `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. Run both independent kernels with `lake env lake comparator --config=../checks/integration-evidence/comparator-both.json`; the saved configuration changes only checker selection relative to the original, with the same targets and permitted axioms. Independent mathematical/source check scripts remain under `checks/`.

Portable complete build, target/whole axiom audits, checker configuration and all three kernel verdicts are under [checks/integration-evidence](../checks/integration-evidence). [The verification record](../checks/build-repair-verification.json) lists source_files and SHA-256 hashes. The source archives are rebuilt deterministically; `submission.sha256` records the archive hash.

The original PR remains open. This bounded repair does not change the mathematical scope or provide a new literature/duplicate assessment beyond the original recorded source boundaries.
