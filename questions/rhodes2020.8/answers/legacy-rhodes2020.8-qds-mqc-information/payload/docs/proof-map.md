# Paper–Lean correspondence

All names below are in namespace `QDSInformation` in `lean/QDSInformation/Main.lean`; the Palomar Solution restates them in `QDSInformationChallenge`. All 37 declarations are exported targets, including supporting arithmetic identities.

| Paper result | Lean declarations |
|---|---|
| Proposition 1: exact six-element constant-distance fiber | `profiles_distinct`, `five_summary`, `five_fiber`, `local_separation` |
| Proposition 1: score formula, optimum, row/column counts | `five_score_formula`, `five_score_bounds`, `five_optimum`, `five_bad_input`, `five_score_column`, `five_score_row`, `five_win_column`, `five_win_row` |
| Theorem 2: deterministic obstruction and first possible taxon size | `deterministic_obstruction`, `four_summary_injective`; lower bound one follows from `five_score_bounds` |
| Theorem 2: randomized expected score and success upper bounds | `expected_score_total`, `expected_win_total`, `randomized_score_bound`, `randomized_win_bound` |
| Theorem 2: simultaneous sharpness by the uniform distribution | `uniform_probability`, `uniform_score_attains`, `uniform_win_attains` |
| Theorem 3: all sparse block summaries and actual full distances coincide | `block_summary_constant`, `block_distance_constant` |
| Theorem 3: optimum, deterministic loss and randomized loss | `block_score_bound`, `block_optimum`, `block_bad_input`, `expected_block_decomposition`, `randomized_block_bound` |
| Lemma 4: three-quartet trade in any ambient set and common context | `three_quartet_trade`, `trade_in_common_context` |
| Theorem 5: same matrix and different realizable optima | `six_summary`, `six_optima_distinct`, `six_optima_realizable` |
| Theorem 5: exact optimum, uniqueness modulo topology, decoder obstruction | `six_unique_A`, `six_unique_B`, `six_no_common_optimum`, `six_decoder_obstruction` |

## Representation boundary

Theorems quantify over intrinsic small-tree encodings, not arbitrary graph presentations. On five taxa, a tree is its two disjoint cherries. On six taxa, a tree is an internal star/path shape with a leaf permutation. Different six-taxon codes can represent the same topology, so uniqueness is equality of the full displayed-quartet signature, not equality of codes. Every binary graph tree has one of these descriptions, as the paper explains; the independent checker confirms exact agreement with all 15/105 graph topologies. A general theorem translating arbitrary graph data to these codes is not part of the Lean library.

For sparse blocks, output codes are tuples of five-taxon restrictions. The paper explicitly gives the backbone-gluing realization argument. The formal theorem concerns exactly that score-relevant product model and includes the actual ambient-size distance matrix. It does not assume the desired optimum or summary equality.

Finite case proofs use `decide` on explicit definitions. The paper's five-taxon hand counting argument explains the same finite certificate; the six-taxon proof is explicitly a finite shape/permutation enumeration. No table of optimized scores is baked into the definitions.

Every numbered statement is represented. Statistical superiority, general complete-input asymptotic ratios, graph isomorphism infrastructure, and Palomar/kernel acceptance are not paper claims.
