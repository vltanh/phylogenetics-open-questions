# Verification record and exact formal boundary

## Status

The mathematical arguments and Lean source were reviewed by the writing agent and a separate research agent. The independent review checked actual path semantics, the integer collision injection, amplification, union bound, multiset contraction and bit bounds. It identified and prompted repairs to the empty-domain case of support isometry, a seed-scaling rewrite, and the cost convention at small input sizes.

**No Lean compilation, elaboration, kernel checking, Comparator execution or NanoDa execution was performed.** This follows the requested no-compilation workflow. Consequently, zero admission placeholders is a source property, not evidence that Lean has accepted the scripts. There may still be elaboration or tactic issues. Human peer review, author endorsement and historical priority are also not claimed.

Pinned environment: Lean `v4.37.0-rc1`, Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, matching the reference layout. The corresponding local Mathlib source was inspected read-only to check the finite-set, multiset, finite-function, `Fin`, cancellation and inverse-on-support APIs used by the proof drafts.

## Paper-to-source alignment

All names below are in namespace `MuFingerprint`; the independent Challenge/Solution restates each target in namespace `MuFingerprintChallenge`.

| Paper | Draft Lean declarations | Mathematical content |
| --- | --- | --- |
| Lemma 2.1 | `pathCount_new`, `count_eq_eval` | Count actual paths by the first edge; unit-target specialization of the scalar recurrence. |
| Lemma 2.2 | `eval_eq_linearHash`, `mass_eq_total_paths` | Scalar recurrence equals the weighted sum of actual path counts; all-one weights give total marked paths. |
| Lemma 2.3 | `mass_bound`, `scalar_bound_by_mass`, `scalar_bound` | Bounds `p_i ≤ 2^i`, `h_i ≤ (Q−1)p_i`, `h_i ≤ (Q−1)2^i`. |
| Lemma 2.4 | `additionTrace_length` | The prescribed cached scalar sweep has one charged addition for each graph edge. |
| Lemma 3.1 | `scalar_collision_count` | Injection from collision samples times `Fin Q` into all samples over exact integers. |
| Lemma 3.2 | `pair_collision_count` | Product counting for independently retained coordinates. |
| Theorem 3.3 | `bad_sample_count` | Union bound over index pairs, including repeated vectors. |
| Lemma 4.1 | `distance_eq_symmetric_difference`, `distance_map_le` | Unnormalized multiset symmetric difference and deterministic contraction. |
| Lemma 4.2 | `distance_map_eq_of_injOn` | Equality under injectivity only on observed support; empty domains included. |
| Lemma 4.3 | `distance_refinement` | Projecting refined sketches can only decrease distance. |
| Corollary 4.4 | `estimate_le_true`, `estimate_refines` | Vector-hash specifications of the network lower bound and refinement. |
| Theorem 5.1(a) | `computedSketches_eq` | Actual scalar graph outputs agree with the vector-hash specification. |
| Theorem 5.1(b) | `computed_le_true` | Every computed output is a lower bound. |
| Theorem 5.1(c) | `exact_of_not_bad` | Every sample separating all unequal observed path vectors is exact. |
| Theorem 5.1(d) | `network_failure_count`, `network_failure_probability` | Finite event-cardinality and rational probability bounds. |
| Theorem 5.1(e) | `computed_refines` | Retaining more coordinates improves the actual computed output. |

The Challenge imports only Mathlib and copies the concrete definitions independently. `sync_palomar.py` verifies those copied definitions and all 23 theorem headers against the library. The Solution imports the substantive library and supplies every target proof; it never imports the Challenge. The only deliberate `sorry` tokens are the Challenge's 23 target holes. No project-specific axioms are declared.

## What the graph formalization means

`Network α n` is a concrete simple DAG, built one vertex at a time with its finite set of earlier out-neighbours and an optional mark. `Path N i a` is an independent recursively defined type of real paths: at a new vertex a path can stop at a matching mark or choose one outgoing edge and continue. This distinguishes different paths to the same terminal marked vertex and permits continuation past an internal mark. `pathCount` is the cardinality of that finite type, not an assumed solution of a recurrence.

`eval` is the scalar graph recurrence. `computedSketches` and `computedDistance` use it directly and contain no input path-count vectors. The bridge theorem proves equality with hashes of actual paths. `vectors` is a **multiset**, preserving equal vectors from different vertices. The paper and code both use symmetric-difference cardinality without a factor of one half.

The probability theorem divides a finite failure-event cardinality by the complete finite sample-space size. Uniform independent weights are represented by all functions `Fin t → α → Fin Q` with equal probability. It does not formalize or certify an operating-system random source or a seeded generator.

## Remaining implementation boundary

The Lean development specifies the recurrence, actual path semantics, event counting and distance formula. It supplies an edge-addition trace, but does **not** verify an imperative array machine, sorting implementation, parser, random-bit provider, extracted executable or a complete RAM/bit-cost semantics. The bit-cost paragraph follows mathematically from the proved magnitude bounds and prescribed edge work plus conventional array and comparison-sorting costs. It explicitly uses an indexed RAM with unit-cost addressing/index arithmetic.

The Python program caches all previously computed vertex scalars. Its counted additions measure the actual loop. The all-one diagnostic pass is separate from the t fingerprint passes. The `--trajectory` option performs additional prefix sorts and is not covered by the single-final-output runtime claim. A successful randomized run does not supply a deterministic exactness certificate.

## Executed checks

`python checks/verify.py` completed successfully. Its reference oracle enumerates literal vertex-sequence paths, independently of the dynamic-programming recurrence. The saved result is `checks/results.json`.

| Check | Observed count |
| --- | ---: |
| Every simple topologically ordered DAG on one through five vertices | 1,099 |
| Leaf-only and repeated/internal marking variants | 2,198 |
| Literal marked paths enumerated | 17,362 |
| Vertex path/magnitude comparisons | 10,810 |
| Distance contraction/refinement checks | 6,400 |
| Exact pairwise collision laws | 1,170 |
| Scalar samples counted in those laws | 13,158 |
| Complete two-round graph sampling laws | 64 |
| Complete graph sample arrays checked | 2,716 |
| Malformed input fixtures rejected | 6 |
| Empty graph checks | 3 |

The duplicate-vector fixture ensures set deduplication would give the wrong result. A diamond DAG illustrates why unrestricted path counts cannot safely be replaced by a fixed small modulus. The example has true distance 4 and satisfies the reported addition and magnitude bounds.

The source synchronization, static no-admission check, v0.4 metadata schema validation and deterministic archive verification are reported by `checks/package_check.py`. PDF creation used two LaTeX passes; all six rendered pages were visually inspected. These checks test different aspects of the package and are not substitutes for proof elaboration or mathematical peer review.
