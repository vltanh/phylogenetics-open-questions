# Exact calibration of incompatible-split tests

**Current verification (2026-12-01): Partial scope retained.** All 8 original targets pass the full pinned build and actual con-ron/NanoDa/Lean checks. The enforcing audit checks 89 public/private/generated declarations using only Lean’s standard three axioms. [Audit](docs/AUDIT.md) · [Source fidelity](checks/source-fidelity.json) · [Portable evidence](checks/integration-evidence) · [Deterministic archive](submission.zip).


**Question:** `huson2005.3` (Huson and Bryant, 2006). **Status:** Partial advance; all eight original targets compiled and kernel-checked.

The [paper](docs/paper.pdf) determines the exact worst-case null rejection probability of the incompatible-pair rule in a fixed additive-noise experiment. Its noise law may be arbitrarily dependent. Independence yields an explicit heterogeneous product formula; for a complete circular split system, calibration reduces to a cubic polygon dynamic program.

For equal marginal null non-exceedance probability `q` and `n ≥ 3` taxa, the exact size is

`1 − q^((n−2)(n−3)/2)`.

The supremum is approached by increasing positive signals on a maximal compatible support. It need not be attained by a finite signal. Calibrating only at the zero-signal star can be anti-conservative: on one conflicting pair, a star calibration with nominal size `α` can have actual worst-case size `√α`.

## Scope

This is an exact statistical calibration result for a specified observation experiment, with a practical exact-rational calibration tool. It is **not** a proof that NeighborNet outputs have independent additive errors, or a completed sequence-based test. A fixed circular order, fixed thresholds, and a justified noise law are prerequisites. The arbitrary dependent-noise theorem supplies the correct target but does not compute the requisite joint probabilities efficiently.

Existing confidence networks, the tree-proportion bootstrap test, and classical polygon dynamic programming are credited. The proposed novelty is the maximal-compatible-support envelope and its calibration consequences. No specialist novelty review or independent human review is claimed.

## Contents

- `docs/paper.tex`, `docs/paper.pdf`: manuscript, all proofs, scope and literature audit.
- `lean/SplitTest/Defs.lean`: explicit graph, null-signal, event, and triangulation definitions.
- `lean/SplitTest/Main.lean`: arbitrary-noise supremum, actual independence bridge, uniform specialization, and power bound.
- `lean/SplitTest/Triangulation.lean`: constructive Bellman optimality certificate.
- `lean/palomar/SplitTest/`: independent Challenge, matching Solution, Comparator configuration, and v0.4 metadata.
- `checks/calibrate.py`: exact heterogeneous fixed-circle calibration and certificate checker.
- `checks/verify.py`: independent exhaustive and exact-rational checks.
- `submission.zip`: prepared Palomar source package; not submitted.

## Reproduce

```bash
python checks/verify.py
python checks/calibrate.py checks/example.json
python lean/scripts/check_alignment.py
```

The included example has size `79/250` and a least-favourable support consisting of diagonals `(0,3)` and `(1,3)`. For a desired significance level, choose thresholds whose calibrated size is at most that level.

The exact checks passed 11,614 structural event identities, 308 finite independent/dependent laws, 625 triangulations, and 140 heterogeneous calibrations through nine taxa. They are corroboration, not proofs for arbitrary size.

To reproduce the completed pinned machine-verification checks:

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=../checks/integration-evidence/comparator-both.json
```

Lean and Mathlib are pinned to `v4.37.0-rc1`. The proof library and Solution contain no `sorry`, `admit`, or added axioms. The Challenge contains exactly eight intentional theorem placeholders. **The full pinned build, all eight original targets, enforcing whole-library audit, con-ron, NanoDa and Lean checks passed.** See [the current audit](docs/AUDIT.md).

## Paper–Lean correspondence

| Paper | Lean declaration (`SplitTest`) |
| --- | --- |
| Theorem 1, increasing least-favourable sequence | `saturation_probability` |
| Theorem 1, full exact null envelope | `exact_null_envelope` |
| Theorem 2, independent outside probability | `independent_outside_probability` |
| Theorem 2, heterogeneous exact size | `independent_null_envelope` |
| Corollary 3, minimum maximal-support size | `uniform_null_envelope_max` |
| Corollary 3, common support-size case | `uniform_null_envelope` |
| Proposition 4, incompatible-pair power | `pair_power_lower_bound` |
| Theorem 5, Bellman certificate | `bellman_exact` |

The classical split/triangulation correspondence is cited background. Theorem 5 is stated on recursive triangulations, exactly as in Lean. The Python operation count is established by inspection of its finite loops; the code is not extracted from Lean.

## Selection and remaining work

The target had no earlier repository draft or relevant prior assignment when selected. Older nearby candidates were screened: the root-unknown galled-tree problem was already answered by Gusfield's later work; NeighborNet split-weight optimization had substantial published advances by 2023. This question offered a direct finite characterization and usable calibration algorithm.

Still open: a justified error law for a real split estimator, selection-adjusted circular orders/thresholds, scalable correlated calibration, and comparative power under sequence-evolution models. The original catalogue question is therefore **partial**, not resolved.

The-Anh Vu-Le directed the work. OpenAI Codex wrote the research and artifacts; an independent agent reviewed the source-level arguments. Apache-2.0; see `LICENSE`.
