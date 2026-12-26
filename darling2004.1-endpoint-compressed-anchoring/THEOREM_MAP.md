# Paper–Lean correspondence

The source namespace is `EndpointAnchoring`. Palomar repeats the definitions in `EndpointAnchoringChallenge`; `Solution.lean` is a complete proof-source replay in that namespace. `sync_challenge_defs.py --check` verifies byte correspondence and the 22 target headers.

| Paper result | Formal declarations | What is proved |
|---|---|---|
| Theorem 1 | `best_spec`, `compress_feasible`, `expand_packed`, `retained_score`, `exact_score_correspondence`, `exact_optimum`, `sharp_candidate_count` | Attained endpoint maxima, direct replacement of arbitrary raw supports, score preservation, exact optimum, and `2 * card ≤ n * (n + 1)` |
| Lemma 2 | `valid_endpoints_unique`, `hasBlock_characterization`, `best_diagonal`, `inside_hull` | Concrete signed-order feasibility, unique endpoints, singleton score, physical hull containment |
| Theorem 3 | `endpoint_recurrence`, `recurrence_unique`, `preprocessing_loop_count` | Correct recurrence and uniqueness for any table satisfying it; exact bounds on finite comparison/predecessor loop index sets |
| Theorem 4 | `compact_binary_model`, `samplePoints_bound`, `sharp_candidate_count` | Equivalent interval-clique constraints and counts of candidates and sampled coordinates |
| Corollary 5 | `threshold_family_equal`, `threshold_optimum_equal`, `threshold_antitone`, `approximation_transfer` | Threshold reuse and transfer of any supplied packing approximation guarantee |
| Section 1 coarsening argument | `coarsening_preserves_threshold` | Any nonempty union of whole feasible blocks remains above a nonnegative threshold, even with signed individual scores |
| Section 5 interval bounds | `per_genome_relaxation` | A joint packing is feasible in each single-genome interval relaxation |

## Parameters and representations

- `M.n` is the number of anchors. The reference order is `0,...,M.n-1` and positive strand.
- `M.g` counts **additional** genomes, so the paper's `G = M.g + 1`.
- Each additional genome supplies injective positions and Boolean strands. `oriented` uses signed coordinates; `Before` includes reference order and the same strand in every genome.
- `Valid M (a,b) B` is an actual nonempty finite collinear support with least and greatest reference indices `a,b`. It does not assume maximality, optimality, or a user-supplied correctness oracle.
- `best` chooses an attained maximum from the finite support family. `hasBlock_characterization` replaces subset-existence tests by a direct comparability test; `endpoint_recurrence` then gives polynomial preprocessing.
- Scores are rational. Main finite block-cover compression actually holds at arbitrary thresholds; the paper restricts to nonnegative thresholds to justify the source maximal-LCB coarsening interpretation.
- The binary model uses a selected endpoint set as the indicator vector. Point constraints count selected intervals covering a sampled input coordinate.

## Explicit formalization boundary

The standard representation of breakpoint LCBs by hull-disjoint strip covers is explained in the paper and credited to the MSR literature. It has been mathematically reviewed and exhaustively checked on small instances, but its graph-component construction is not a separate Lean theorem here. The finite coarsening weight argument is proved.

Theorem 3's implementation claim is supported by the proved recurrence/uniqueness and the explicit loop index counts. No machine instruction-cost semantics, rational bit-cost model, memory model, or proof of Python-to-Lean refinement is claimed. The binary-model file exporter and branch-and-bound code are checked reference implementations. Existing split-interval approximation analysis is background; `approximation_transfer` proves the exact conditional transfer, without assuming that external analysis as a new Lean axiom.

These boundaries are the same in the manuscript, README, metadata, and submission instructions. All proof sources are uncompiled.
