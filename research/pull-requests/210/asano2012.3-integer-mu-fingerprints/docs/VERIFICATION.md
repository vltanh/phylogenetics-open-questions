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

The Challenge imports only Mathlib and copies the concrete definitions independently. `sync_palomar.py` verifies those copied definitions and all 40 theorem headers against the library. The Solution imports the substantive library and supplies every target proof; it never imports the Challenge. The only deliberate `sorry` tokens are the Challenge's 40 target holes. No project-specific axioms are declared.

## Small-prime extension

The strengthened paper's Section 6 adds 17 targets, bringing the total to 40.

| Paper | Draft Lean declarations | Content |
| --- | --- | --- |
| Lemma 6.1 | `modular_eval_eq`, `pathCount_le_power` | Actual modular graph recurrence equals path-vector hashing; concrete coefficient bound. |
| Lemma 6.2 | `prime_divisor_count` | At most M distinct primes divide a positive integer at most `2^M`. |
| Lemma 6.3 | `fixed_prime_collision_count` | Direct injection updating one selected prime/target weight in the actual product space. |
| Lemma 6.4 | `prime_scalar_collision_count` | Bad-prime contribution and good-prime collisions together give at most one-half collision probability. |
| Theorem 6.5 | `modular_computed_eq`, `modular_computed_le`, `modular_exact_of_not_bad`, `modular_network_failure_count`, `modular_network_failure_probability`, `modular_computed_refines` | Full concrete network guarantee, finite count and rational probability, including retained-coordinate refinement. |
| Lemma 6.6 | `modular_scalar_bound` | Every canonical residue is less than its selected prime. |
| Corollary 6.7 | `prime_supply_quadratic`, `exists_small_prime_pool` | Elementary quadratic supply and actual pool existence. |
| Corollary 6.8 | `prime_supply_quasilinear`, `prime_supply_bitlength`, `exists_fast_prime_pool` | Sharper count with explicit integer parameter, binary-length instantiation, and actual `4M+3`-prime pool below `64(M+1)size(M+1)`. |

The probability space is `PrimeIndex × PoolWeights`, where `PoolWeights` contains a weight array for every pool prime. Its fibers over primes have equal size, so prime choice is uniform; the selected component has the uniform field-weight marginal. This is a mathematical coupling of the implementation's uniform-prime-then-uniform-weights draw. **Unused primes' weights are never generated by the executable.** Uniform sampling from a dependent disjoint union of field arrays would have the wrong law and is not used.

The new sources were independently reviewed again. The review checked dependent function updates, the subtype/product-to-sigma cardinality bridge, bad-prime averaging, prime supply and actual graph semantics. It also corrected `Function.update_same` to the pinned API `Function.update_self` in the original integer collision source. No compilation was run.

`checks/modular_verify.py` passed 6,594 literal-path modular sweeps, 1,073 exact conditional field laws, 95 exact uniformly mixed prime-pair laws, 462,373 enumerated field-weight arrays and 33 verified prime pools. It separately exercises a bad prime, empty graphs, the example and a 100-diamond DAG with `2^100` paths but 14-bit stored residues. Finite averaging uses exact rational weights `1/(K p^d)`, not a biased disjoint-union count.

The modular scalar bound formalizes canonical residues. The implementation maintains them with one conditional subtraction after each edge addition; this imperative loop, random-provider implementation and doubling sieve are not extracted or kernel-verified. Prime supply and the entire mathematical sampling law are formal proof drafts, with no assumed collision oracle and no assumption of a prime-generation oracle.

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

The source synchronization, static no-admission check, v0.4 metadata schema validation and deterministic archive verification are reported by `checks/package_check.py`. PDF creation used two LaTeX passes; all rendered pages were visually inspected. These checks test different aspects of the package and are not substitutes for proof elaboration or mathematical peer review.
