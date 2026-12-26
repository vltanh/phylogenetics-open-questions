# Current source repair, verification and scope

Status remains **Partial**. Partial theoretical advance: common pair/triple reparameterization and an exact symmetric beta-root quartet-star mutation-omission/ascertainment boundary. General misspecified SNAPP likelihood consistency, strictly resolved-tree topology/posterior behavior, asymmetric mutation and other root distributions remain open.

## Executed verification

The unchanged Lean 4.37.0-rc1 / Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` project passes the full original Lake build (batch 7123) and all **23 original Comparator targets**. The enforcing import-all audit checks **168 public/private/generated declarations**, including Solution, and accepts only `propext`, `Classical.choice`, `Quot.sound`. Actual con-ron verifies **11,302** exported declarations; NanoDa and Lean accept. The original checker configuration/target list is byte-identical; the portable configuration adds both independent kernels. Intentional Challenge placeholders are independent specifications and are excluded from proof-bearing audits.

## Faithful repairs

Current module imports/exposure preserve original equations; explicit denominator cancellation repairs beta/root-ratio algebra; the positive-factor multiplication equivalence replaces a renamed order API. The original algebraic arguments and all theorem headers are retained. Standalone Challenge/Solution generation remains exact and now preserves the complete audit and deterministic source archive.

All original theorem headers, hypotheses, definition equations and computational models are preserved. The toolchain, manifest, Lakefile and target configuration remain byte-identical. The original mathematical theorem/proposition/corollary and proof environments remain byte-identical; only verification prose and a current scope/route note changed in the manuscript. The PDF was rebuilt. The [fidelity report](../checks/source-fidelity.json) records original and current hashes against the immutable PR snapshot, including any preexisting WIP. [The source inventory](../checks/build-repair-verification.json) lists every current Lean file/hash.

## Routes and formal boundary

Lean checks finite pattern/moment algebra, telescoping, the exact threshold, inverse/uniqueness and finite epsilon certificates. Kingman/Wright–Fisher construction and duality, beta integration, logarithmic drift realization and graph-level existence of pair witnesses remain manuscript/background bridges. The fourth-moment target represents the gap; the theorem's triple-law consequence is composed from separate reconstruction targets and the stochastic bridge, recorded as one route scope mapping.

The route audit is compared with the paper's actual mathematical dependencies. For #119 it records one original finite-core mapping difference for the fourth-moment theorem's separate triple-law consequence. For #120 the two implicit references via equations (4) and (6) are included in the manually checked paper route inventory. Current route and complete axiom/kernel logs are in [portable evidence](../checks/integration-evidence). No target is promoted from a finite algebraic or supplied-noise result to a whole estimator/theory theorem.

## Original source and catalogue scope

The exact catalogue question and paper model were reviewed against the original primary source, as recorded in [source review](../checks/source-review.json). These packages remain our Partial advances; this repair makes no complete verified-literature resolution, solved claim or new exhaustive novelty certification. No second whole-contribution package was found under the same question ID in the current catalogue.

## Reproduce

From `lean/`, run `lake build`, `lake env lean scripts/Audit.lean`, and `lake env lake comparator --config=../checks/integration-evidence/comparator-both.json`. Run `python3 checks/verify.py` from the package directory and the package-specific source synchronization checker. The route checker from formalize-math-paper uses `docs/paper_routes.tsv` plus the freshly generated `.lake/route_deps.tsv`; use the included differences file for #119. The official metadata schema is included under `checks/` (validation needs PyYAML/jsonschema). `python3 checks/make_submission.py` builds deterministic sources, paper and portable evidence; manifests and archive parity are checked independently.

No catalogue edits, PR updates, merge, staging, commit, external submission, human review or author endorsement is claimed by this package verifier. The original PR remains open.
