# Current source repair, verification and scope

Status remains **Partial**. Partial theoretical advance: exact incompatible-pair null envelope and calibration under a fixed additive-noise experiment, with arbitrary dependence, independent heterogeneous specialization and recursive-triangulation Bellman certificate. It does not justify a noise law or selected circular order for a real split estimator, and does not complete the original sequence-based adequate-power test.

## Executed verification

The unchanged Lean 4.37.0-rc1 / Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` project passes the full original Lake build (batch 7126) and all **8 original Comparator targets**. The enforcing import-all audit checks **89 public/private/generated declarations**, including Solution, and accepts only `propext`, `Classical.choice`, `Quot.sound`. Actual con-ron verifies **18,460** exported declarations; NanoDa and Lean accept. The original checker configuration/target list is byte-identical; the portable configuration adds both independent kernels. Intentional Challenge placeholders are independent specifications and are excluded from proof-bearing audits.

## Faithful repairs

Preserved the preexisting strong-induction constructor-name repair. A compatibility abbreviation restores the original Irreflexive proposition with exactly its universal no-loop meaning. Explicit finite-insert equality substitutions preserve the maximal-support proof; updated finite-cardinality, addition-order, ENNReal nonnegativity and explicit-preimage rewrites repair current APIs without changing any original header or assumption.

All original theorem headers, hypotheses, definition equations and computational models are preserved. The toolchain, manifest, Lakefile and target configuration remain byte-identical. The original mathematical theorem/proposition/corollary and proof environments remain byte-identical; only verification prose and a current scope/route note changed in the manuscript. The PDF was rebuilt. The [fidelity report](../checks/source-fidelity.json) records original and current hashes against the immutable PR snapshot, including any preexisting WIP. [The source inventory](../checks/build-repair-verification.json) lists every current Lean file/hash.

## Routes and formal boundary

The generic statistical theorems use actual Mathlib measures and actual iIndepFun independence; the arbitrary-noise theorem remains the original outer-measure identity without extra measurability assumptions. Classical split/polygon duality and triangulation counts, Gaussian CDF evaluation, real-estimator noise justification, selected-order adjustment and the Python runtime are external mathematical/implementation boundaries.

The route audit is compared with the paper's actual mathematical dependencies. The source-specific route inventory and any scope-mapping differences are explicit in the included TSV files. Current route and complete axiom/kernel logs are in [portable evidence](../checks/integration-evidence). No target is promoted from a finite algebraic or supplied-noise result to a whole estimator/theory theorem.

## Original source and catalogue scope

The exact catalogue question and paper model were reviewed against the original primary source, as recorded in [source review](../checks/source-review.json). These packages remain our Partial advances; this repair makes no complete verified-literature resolution, solved claim or new exhaustive novelty certification. No second whole-contribution package was found under the same question ID in the current catalogue.

## Reproduce

From `lean/`, run `lake build`, `lake env lean scripts/Audit.lean`, and `lake env lake comparator --config=../checks/integration-evidence/comparator-both.json`. Run `python3 checks/verify.py` from the package directory and the package-specific source synchronization checker. The route checker from formalize-math-paper uses `docs/paper_routes.tsv` plus the freshly generated `.lake/route_deps.tsv`; use the included differences file for #119. The official metadata schema is included under `checks/` (validation needs PyYAML/jsonschema). `python3 checks/make_submission.py` builds deterministic sources, paper and portable evidence; manifests and archive parity are checked independently.

No catalogue edits, PR updates, merge, staging, commit, external submission, human review or author endorsement is claimed by this package verifier. The original PR remains open.
