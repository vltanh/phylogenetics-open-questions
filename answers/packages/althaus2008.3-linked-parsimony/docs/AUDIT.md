# Pinned compilation repair and verification

Status remains **Partial**. Exact finite linked-site rational optimization and subdivision bounds in the adopted interfaces. The general arbitrary-cost pruning question remains Partial: original Hamming-specific pruning is not generalized, and graph serialization/incidence, topology-generator completeness, graph-wide subdivision lifting and implementation/runtime extraction remain outside Lean. transformWork remains a separate table-circuit recurrence, not an execution theorem for denotational transform.

The original manuscript and PDF remain byte-identical. Their source-creation verification wording is historical. This repair verifies the imported mathematical advance; it does not provide a complete answer to the broad catalogue question or a new literature-resolution claim.

## Executed checks

The unchanged Lean v4.37.0-rc1 / Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 project passes its full original Lake build (batch 7115). All **16 original Comparator targets** pass the target axiom audit and con-ron, NanoDa and Lean. Con-ron verifies 6,644 exported declarations. The enforcing complete-library audit checks **456 public/private/generated declarations**, including Solution, and permits only `propext`, `Classical.choice` and `Quot.sound`. Deliberate Challenge placeholders are excluded from proof-bearing audits.

## Source fidelity

Preserved the pre-existing strong-induction constructor renames and synchronized them with the library. Added a low-priority classical Fintype instance for original finite-function domains, copied to both independent snapshots; existing definition equations remain unchanged. Corrected addition-monotonicity API orientation, explicit finite-minimum arguments and witness sums, dependent induction elaboration, list membership/splitting/replication APIs and a prematurely closed degree-balance doc comment. The original transform, history, message and cycle-removal proof routes and every original type header are retained. Generated each independent Challenge statement in its own section with exactly the source module variable context. This preserves the source universe parameter names and all literal type headers; it fixes the actual Comparator mismatch caused by combining unrelated variables in one context, without changing the quantified model.

All **80 original theorem/lemma headers** are preserved modulo whitespace. 0 headers have whitespace-only lexical repairs; all other headers are byte-identical. The original target configuration/list, toolchain, manifest, Lakefile, manuscript and PDF are byte-identical. Original definition equations and computational models are preserved; added compatibility instances introduce no assumptions. [The fidelity report](../checks/source-fidelity.json) records raw-original and repaired hashes against the immutable PR archive.

## Reproduce

From `lean/`, run `lake build`, `lake env lean scripts/Audit.lean`, and `lake env lake comparator --config=../checks/integration-evidence/comparator-both.json`. The portable checker configuration changes only checker selection relative to the original, keeping every target and axiom policy. Independent exact/example tests and source synchronization remain under `checks/` and `lean/scripts/`.

Complete portable build, target/whole audits and all three kernel verdicts are in [checks/integration-evidence](../checks/integration-evidence). The [verification record](../checks/build-repair-verification.json) lists every Lean source file and hash. Source archives are deterministic and include the original paper plus current evidence. This package pass does not change catalogue status, merge the original PR, or claim external registry acceptance/human peer review.
