# Pinned compilation repair and verification

Status remains **Partial**. Clock JC69 triple calibration with one common ancestral population parameter, full-site moment image/inverse, terminal-channel invariant and unrestricted all-pairs scalar identity. General model/estimation extensions remain Partial. Sampling consistency, arbitrary-taxon stochastic tree construction, graph reconstruction and statistical asymptotics remain cited background; qAge joint estimation is credited.

The original manuscript and PDF remain byte-identical. Their source-creation verification wording is historical. This repair verifies the imported mathematical advance; it does not provide a complete answer to the broad catalogue question or a new literature-resolution claim.

## Executed checks

The unchanged Lean v4.37.0-rc1 / Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 project passes its full original Lake build (batch 7110). All **19 original Comparator targets** pass the target axiom audit and con-ron, NanoDa and Lean. Con-ron verifies 40,410 exported declarations. The enforcing complete-library audit checks **121 public/private/generated declarations**, including Solution, and permits only `propext`, `Classical.choice` and `Quot.sound`. Deliberate Challenge placeholders are excluded from proof-bearing audits.

## Source fidelity

Raised the proof-local elaboration budget for the existing explicit finite JC sums, beta-reduced the original interval-integral integrand before the moment rewrite, supplied its explicit nonnegative rate, and removed a redundant definitional simplification. The ordinary-pruning, early/late coalescent integral and algebraic inversion route, definitions and all original type headers are unchanged.

All **72 original theorem/lemma headers** are preserved modulo whitespace. 0 headers have whitespace-only lexical repairs; all other headers are byte-identical. The original target configuration/list, toolchain, manifest, Lakefile, manuscript and PDF are byte-identical. Original definition equations and computational models are preserved; added compatibility instances introduce no assumptions. [The fidelity report](../checks/source-fidelity.json) records raw-original and repaired hashes against the immutable PR archive.

## Reproduce

From `lean/`, run `lake build`, `lake env lean scripts/Audit.lean`, and `lake env lake comparator --config=../checks/integration-evidence/comparator-both.json`. The portable checker configuration changes only checker selection relative to the original, keeping every target and axiom policy. Independent exact/example tests and source synchronization remain under `checks/` and `lean/scripts/`.

Complete portable build, target/whole audits and all three kernel verdicts are in [checks/integration-evidence](../checks/integration-evidence). The [verification record](../checks/build-repair-verification.json) lists every Lean source file and hash. Source archives are deterministic and include the original paper plus current evidence. This package pass does not change catalogue status, merge the original PR, or claim external registry acceptance/human peer review.
