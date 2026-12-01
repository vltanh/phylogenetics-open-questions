# Manuscript–Lean correspondence

All named declarations below live in namespace `CompressedDCT`. The independent
Palomar Challenge exports **every theorem in the library**, with byte-identical
canonical definitions and identical theorem signatures. Its standalone Solution
replays all proof bodies; it does not import the Challenge or use aliases into a
separately defined inductive type. `lean/scripts/sync_submission.py --check`
checks that correspondence mechanically at source level.

The pinned project builds. All **111 original targets pass independent Lean and NanoDa checks**. The enforcing library and replay audits cover 589 and 583 declarations. [VERIFICATION.md](VERIFICATION.md) records executed checks and their boundaries.

## Every numbered statement

| Paper statement | Formal declarations and exact role |
|---|---|
| Lemma 2, consecutive source gap semantics | `clock_spacing`, `occupied_prefix`, `source_push_eq`: the source's initial consecutive occupied block is exactly the coordinate equality test. `tail_clock_valid` and `suffix_baseline` instantiate these facts on the actual unprocessed suffix. |
| Lemma 2, closed endpoint and source cost | `clear_raised`, `sweep_raised`, `sweep_on_domain`, `general_gap_cost`: finite induction gives `max(u_j,r+j)` and exact accumulated unit cost. `suffix_gap_compression` applies this to offset `p`, preserving all earlier clocks and all coordinates outside the finite tree domain. |
| Lemma 2, legal expansion and height | `offset_raised_ge`, `offset_raised_clock_valid`, `suffix_block`, `suffix_path`, `offset_raised_path`: high-to-low blocks expand to a valid unit clock path with exactly the stated cost. `clock_path_dct_valid` retains rank uniqueness, leaf uniqueness, and the full rank set. `target_room` and `offset_raised_height` give the actual bound `m`. |
| Lemma 3, two representatives | `two_representatives` proves the laminar-family characterization used for rooted-tree clades. The laminarity of rooted-tree clades is standard background; no finite-taxon enumeration is used. |
| Lemma 3, rank crossing | `rank_crossing_lca` proves the actual rank-map effect on the two-leaf MRCA. `no_child_rank_certificate` derives the needed local certificate from the predecessor's absence as an immediate child. `rank_swap_dct_valid` proves full validity of the resulting raw tree. `rank_preserves_lower_subtree` fixes all previously processed subtree labels. |
| Lemma 3, NNI crossing | `nni_oriented_pair_lca` covers either representative direction and all four left/right patterns. `nni_oriented_context_dct_valid` derives full output validity from input validity at arbitrary depth. `nni_oriented_context_preserves_lower_subtree` preserves every earlier fixed subtree. `crossing_actual` and `crossing_preserves_dct_valid` unify the actual rank and NNI cases. |
| Lemma 4, legal empty-interval descent | `lower_clock_valid` and `lower_clock_path` derive legal unit expansions from the actual sorted-clock conditions. `predecessor_pull` proves the concrete jump to one above the predecessor and its consecutive-time condition. `pull_event_cost` combines jump and crossing cost. |
| Lemma 4, finite crossing count | `crossing_run_count` derives one-rank descent from a sequence of actual raw rewrites, then `actual_crossing_bound` gives `N−1−i`. It does not assume an abstract rank-decrease oracle. `actual_phase_block_bound` charges the upward blocks, downward jumps and crossings. |
| Theorem 1, state and cost across all phases | `compile_event` proves one-event full-state and cost equality, including suffix-offset gaps. `compiled_script_exact` inductively assembles every event into equal final raw states and total costs. `compiled_distance_transfer` transfers the original source algorithm's final-state and shortest-length conclusion as an explicit premise. |
| Theorem 1, certificate size | `actual_phase_block_bound` and `total_block_bound` prove the uniform per-phase and total bound of at most `2N²` blocks. Each clock block has the legal expansion above, and every crossing is a legal raw topology/rank update at consecutive times. |

## How the main theorem is assembled

The source algorithm processes target vertices in time order and supplies the
already-fixed target child clades. This is the published FindPath+ prefix
invariant. At each phase the source's absent-time loop is represented by
`Event.gap p k s`, where `p` is the number of fixed internal ranks. The source
semantics runs the repeated unit push on `tailProfile p u`, while the compiled
semantics splices in its closed form. The fixed prefix remains unchanged.
`suffix_baseline` supplies the gap precondition from the next unprocessed time.

Each source descent is split at occupied predecessor ranks. A maximal downward
length interval becomes `Event.lower i r`; each rank or NNI rewrite is a shared
topology event. The direct jump and raw crossing lemmas above prove legality and
the decreasing occupied-rank bound. The two representative argument determines
the same source NNI. Consequently the whole finite source phase schedule has a
`SourceReady` interpretation. The paper makes this schedule identification; Lean
proves the new event transformation and its arbitrary finite composition.

`compiled_script_exact` states equality of **both** full output states and
accumulated costs; neither equality is an input premise. Only after this new
theorem is proved does `compiled_distance_transfer` take the published source
conclusion. The source conclusion is an ordinary theorem parameter, not a new
axiom. The source's complete algorithm and geodesic proof are not re-formalized.

Raw shapes retain child order as a representation detail. Their clocks and
ordered raw outputs agree exactly between the two evaluators. The target of
FindPath+ is the biological, unordered labelled tree; the arbitrary printed
left/right serialization of the target is not part of the distance definition.

## Prose analysis and implementation boundaries

The mathematical event and block bounds are formalized. The `O(n²)` word count,
`O(n)` working-memory count, word size, and bit-operation analysis follow in the
manuscript by explicitly counting array passes and constant-size updates. Lean
does not contain a machine-cost semantics, a Python interpreter, or an extracted
executable. Those runtime statements are not described as kernel-verified.

The raw implementation is independently checked against graph BFS and a literal
unit protocol, as recorded in `VERIFICATION.md`. Its default mode implements the
operation count in the paper; diagnostic invariant checking adds extra work.

## Dependency boundaries

- **Published background:** DCT unit-move definitions; FindPath+ shortestness and
  its processed-clade prefix invariant; rooted-tree clade laminarity.
- **New proved draft content:** gap formula and source-cost identity; complete
  suffix-state simulation; legal long clock blocks; actual raw rank/NNI effects,
  validity and fixed-subtree preservation; finite event and block bounds; complete
  source/compiled script equality.
- **Executed verification:** pinned build, all 111 original target audits, independent Lean/NanoDa comparison, and enforcing whole-library and standalone replay audits.
