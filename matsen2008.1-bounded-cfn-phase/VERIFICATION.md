# Verification record

Date: **November 29, 2026**. Status: **source-reviewed, uncompiled**.

## Performed

The mathematical proof and sensitive Mathlib API usage were reviewed independently by another AI agent. The review covered the sum-of-squares inequality, its equality conditions, necessity of the threshold, all sixteen witness weights, singleton boundary and four aggregate weights, Walsh perturbations and explicit radius, and the inward-step bound. The primary-source comparison was reviewed separately. No human endorsement is implied.

`python3 checks/verify.py` passed and wrote `checks/verification.json`:

| Independent exact check | Count |
| --- | ---: |
| Symbolic SOS identities | 2 |
| Literal hidden-root pattern probabilities against Fourier inversion | 2,304 |
| Interior-grid inequality/equality checks | 1,875 |
| Exact equality cases on that grid | 12 |
| Below/equal/above threshold fixtures | 12 |
| Vertices of the example's seven-dimensional common box | 128 |
| Topology-specific box-vertex certificates | 384 |
| Strict inward constructions | 3 |
| Symbolic full-rank boundary-weight determinant | 1 |

All arithmetic uses `Fraction` or SymPy; no floating-point tolerance determines a pass. The example's closed-box radius is `9/16900`. Across all 384 box-vertex certificates the minimum weight is `187/12168`. The checks are implementation and identity checks, not substitutes for proofs of the universal mathematical statements.

`python3 checks/make_targets.py --check` verifies fourteen exact library/Challenge/Solution signatures, the Comparator target list, and the target/audit ledgers. `checks/audit_static.py` checks the import boundary, no research theorems in the definitions file, absence of admissions/custom axioms/unsafe mechanisms in the proof library and Solution, the pinned manifest project name, and metadata alignment. With the official v0.4 schema supplied, all metadata fields pass JSON Schema validation. Results and the schema digest are saved in `checks/static-verification.json` and `checks/schema-source.json`.

The final six-page PDF was built twice, rendered to six PNGs, and every page visually inspected. No clipped content, overlapping text, or overfull boxes remain. A reference paragraph's underfull spacing is cosmetic.

`checks/package.py --check` verifies the ZIP inventory, every payload byte, the SHA-256 manifest, archive hash and submission metadata. Its deterministic timestamps permit byte-for-byte reproducible rebuilding from unchanged files.

## Not performed

Lean elaboration, Lean compilation, kernel proof checking, execution of `#print axioms`, Palomar Comparator, NanoDa, human review and registry submission/acceptance were **not run**. The user did not require compilation. Source review cannot rule out elaboration errors.

The expected/permitted axiom list is the usual `propext`, `Classical.choice`, `Quot.sound`; it is not an executed transitive axiom audit. There are no explicit new axiom declarations in the source. Fourteen intentional Challenge `sorry` tokens are excluded from the admission-free proof-library/Solution claim.

## Correspondence

| Paper result | Proof module(s) | Selected declarations |
| --- | --- | --- |
| Lemma 2.1 | Bounds | `observedAt_fourier` |
| Lemma 2.2 | Bounds | `triple_sos`, `triple_polynomial_zero_iff`, `component_triple_bound`, `component_equality` |
| Theorem 2.3 | Bounds, Witness | `common_threshold_iff`, `common_witness` |
| Theorem 3.1 | Boundary | `common_boundary_singleton`, `boundary_support` |
| Proposition 3.2 | Boundary | `balanced_weights_unique` |
| Theorem 4.1 | Interior | `bump_moments`, `common_perturbation`, `explicit_common_cube` |
| Corollary 4.2 | Inward | `inward_step_properties` |

The library also proves intermediate mixture inequalities and positive score bounds used in the paper. The representation predicate ranges over arbitrary finite actual CFN component lists with normalized nonnegative weights. The exact Python program is independently checked but is not itself refined into Lean. Literature background, branch-length logarithm interpretation, and claims about unmodeled random priors are not formal targets.
