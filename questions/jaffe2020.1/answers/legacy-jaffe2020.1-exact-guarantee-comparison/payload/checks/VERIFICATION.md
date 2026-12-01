# Verification record

Checked on November 30, 2026 with Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

## Formal verification

- The complete pinned Lake project builds. The integration runner's batch **3468**, PR **191**, reports `audited`, with all **18 original target signatures** checked.
- Independent Comparator accepts the Solution against the separately compiled Challenge using both the **NanoDa** and **Lean default** kernels.
- `scripts/FullAudit.lean` traverses all **235 development declarations**, including helpers, recursive definitions and the Solution wrappers. Transitive dependencies contain only `propext`, `Classical.choice`, and `Quot.sound`. Challenge is excluded because its 18 target placeholders are intentional.
- No proof development or Solution contains `sorry`, `admit`, a project `axiom`, `unsafe`, or `native_decide`.
- All 50 original library theorem statements, all 18 Challenge and Solution target signatures, the canonical `Defs.lean`, and the Comparator configuration are preserved against the archived PR #191 source. Repairs make the original proofs elaborate: explicit Euclidean-operator map parameters, finite sums over the recursive leaf types, explicit sum injections, and pendant-scaling simplification. The generator uses an ordinary leading comment so that Challenge's import remains at the beginning of its module.

## Source scope and literature

The primary Jaffe source was checked at Equations (2), (3), (5), (8), Theorem 4.9 / Equation (25), and Section 6. The exact catalogue question asks for a rigorous comparison of these sufficient guarantees beyond the source's equal-edge, high-affinity discussion. The development compares the two full sufficient-condition sets in real symmetric zero-diagonal error matrices. It retains distinct directional determinant bounds `δ, ξ` and symmetric edge upper bound `q²` and handles both source radius regimes.

The original algorithmic recovery theorems supply the interpretation and remain cited background. The formal claims concern exact containment of their stated certificate sets, with positive-affinity and pendant-scaling witnesses. They do not claim an ordering of empirical accuracy, sample success probability, or algorithmic failure. The recursive binary-tree model is specified explicitly in the manuscript. No claim about arbitrary empirical Markov matrices is hidden in the positive-affinity witness.

The refreshed repository and primary-literature search found no second canonical answer to `jaffe2020.1` and no verified complete published answer to this exact containment question. Archived PR snapshots are provenance copies. This unpublished complete answer stays **Claimed**, rather than Solved/Literature. See `RESEARCH.md` for sources and limitations.

## Companion checks

The independent adjacency-list/path-product checker passes again. Exact `Fraction` arithmetic covers **84 trees** with 4–32 leaves, **9,732 path entries**, **84 cherry bounds**, **522 row bounds**, and **9,732 pendant-scaling identities**. NumPy spectral calculations check **13,056 box vertices**, **77 positive one-pair witnesses**, and **84 strict upper witnesses**. Noninteger powers and eigenvalue checks are numerical, as recorded in `results.json`.

The source checker validates metadata against the bundled official v0.4 schema, exact generated definition/signature alignment, pinned revisions, the PDF format and source hygiene. It does not run Lean; formal execution is recorded separately above. The updated manuscript PDF was rebuilt and all six pages visually inspected. The deterministic archive contains the current sources and PDF; `MANIFEST.sha256` and `submission.sha256` record byte integrity.

## Reproduction

From this directory:

```bash
python checks/verify.py
python checks/static_check.py
python lean/scripts/sync_palomar.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lean scripts/FullAudit.lean
lake env lake comparator --config=palomar/GuaranteeComparison/comparator.json
```

Use the pinned manifest and a provisioned Comparator. Build the PDF with `latexmk -pdf -halt-on-error -interaction=nonstopmode -cd docs/paper.tex` (or Tectonic), then run `python checks/package.py` from the question directory and verify both checksum files. Python checks require NumPy, PyYAML and jsonschema. No Palomar upload, registry acceptance, or independent human review is claimed.
