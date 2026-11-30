# Exact paper / Lean correspondence

All definitions in the independent Challenge are copied byte-for-byte from
`lean/ScotlandNoise/Defs.lean` under their original names. The Challenge imports
only Mathlib; the Solution imports the proved library, not the Challenge.

| Paper | Exact statement and route | Lean |
|---|---|---|
| Lemma 1 | Every 4-bit pattern has the same root message under the three pairings; its cost is base cost minus the supported-pairing indicator. | `quartet_table` |
| Lemma 2 | Costs add under grafting; a simultaneous rearrangement changes total cost by the sum of local vote differences. | `family_cost_difference`; `leafSum_eq_sum` turns the tree traversal sum into an ordinary finite sum when every label occurs once. |
| Lemma 2 | Optimality against all local rearrangements is equivalent to each local vote inequality; global MP implies this. | `family_optimal_iff`, `mp_implies_family` |
| Lemma 3 | Failure occurs exactly when all three columns support the same wrong pairing; 4080 of 4096 blocks survive. | `unsafe_iff`, `local_safe_card`, `noise_block_card` |
| Theorem 4 | Global MP probability is at most `(255/256)^r` under the explicit two-vote signal allowance. | `three_noise_mp_bound` |
| Theorem 4 | With exact local signal votes `(2,0,0)`, family survival equals `(255/256)^r`, including ties. | `three_noise_family_exact` |
| Theorem 5 | The explicit local repair reduces total score by the number of unsafe gadgets. Total observed counts give the same choice, and the resulting local optimizer is family-optimal for arbitrary alignments. | `repair_gain_count`; `observed_repair_eq`; `observed_repair_optimal`; finite local identities `repair_table`, `observed_repair_table` |
| Corollary 6 | Two canonical cherry characters per gadget plus arbitrary macro characters give exact votes `(2,0,0)` and inherit both probability conclusions. | `canonical_exactSignal`, `canonical_mp_bound`, `canonical_family_exact` |
| Corollary 6 | A backbone exists for every positive gadget count; the geometric bound tends to zero. | `comb_unique`, `every_size_bound`, `survival_tends_to_zero` |
| Counts used in the full-split interpretation | Canonical signal has `2r+card β` characters and `4r` taxa; choosing `card β=2r−3` gives `4r−3`. | `canonical_character_count`, `full_split_count`, `label_count` |

The full-split interpretation uses standard graph facts: an unrooted binary
`r`-leaf backbone has `2r−3` edges; all of those edges become internal after
expansion, and the other internal edges are the two cherry edges per gadget.
Fitch's equivalence with internal-state minimization and split-system uniqueness
are cited background. The formal probability theorem itself covers arbitrary
macro characters and therefore does not assume a graph-theoretic conclusion.

All 20 independent target signatures match the library and Solution exactly.
No compilation/elaboration claim is made by this source correspondence check.
