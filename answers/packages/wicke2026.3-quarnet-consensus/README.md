# Exact and hard quarnet consensus inside one blob

Partial result for [wicke2026.3](../../../questions/wicke2026.3.json).

This directory gives an exact algorithm and a four-input hardness result for
quarnet consensus inside a single level-1 blob. All inputs and candidates have
the same pendant subtrees, tree of blobs and hybrid attachment. Their cyclic
attachment order may vary. The objective counts disagreements on **every actual
four-taxon set**, using the triangle-free quarnet convention of
[Squirrel](https://doi.org/10.1093/molbev/msaf067).

See the [paper](docs/paper.pdf) and [proof correspondence](VERIFICATION.md).

## Results

| Result | Content |
|---|---|
| Restriction formula | Repeated attachment ports contribute no disagreement. Four distinct ports contribute a middle-port discrepancy if the hybrid is present, or a first-two/last-two split discrepancy otherwise. Attachment multiplicities are products of taxon-group sizes. |
| Exact algorithm | A subset dynamic program finds the optimum in `O(M d^4 + d^4 2^d)` arithmetic operations for `M` inputs and `d` nonhybrid attachments. It also handles nonnegative integer-weighted quarnet frequencies, including incompatible observations. |
| Hardness | The decision problem is NP-complete even for four valid input networks sharing the tree of blobs and hybrid attachment. This is hardness of the **constrained candidate problem**. |

The algorithm charges each hybrid-containing quarnet when its middle ordinary
port is appended, and each tree quartet when its second ordinary port is
appended. Thus the already placed set determines every next insertion cost.
The theoretical working memory is `O(d^4 + 2^d)` with streamed cost-table
preprocessing. The solver builds these tables one input order at a time.

The hardness proof reduces four-ranking Kemeny consensus. Two pendant groups,
the hybrid group `H` and an ordinary anchor group `O`, have `K` actual leaves
each. For `m` variable attachments and `M` rankings, put

```text
K = 2M C(m,3) + M C(m,4) + 1
R = M (2K C(m,3) + C(m,4)) < K².
```

The full score is `K² × anchor_score + residual`, with residual between `0` and
`R`. A candidate may place `O` anywhere. Writing its order as `L,O,R`, unfolding
it to `O,R,reverse(L)` never increases the anchor score. Same-side pairs retain
their answer, while opposite-side pairs disagree with every input.
Consequently the full-score threshold `K²B + R` is equivalent to a Kemeny bound
`B`. This uses the published four-voter hardness theorem of
[Dwork, Kumar, Naor and Sivakumar](https://www.wisdom.weizmann.ac.il/~naor/PAPERS/rank_www10.html),
Theorem 11 and Appendix B.

## Run the exact solver

```sh
python3 checks/consensus.py checks/example.json
python3 checks/verify.py
python3 lean/scripts/package.py --check
python3 lean/scripts/static_audit.py
```

The solver accepts a JSON `profile` of permutations of the same ordinary port
labels (use strings for JSON size keys), optional positive integer `sizes`, and optional positive integer
`hybrid_size`. It returns an optimal port order, full taxon-quartet disagreement
score, number of states, and number of taxa. The hybrid port is implicit.

For a frequency table, supply ordinary `ports` and `rows` instead. Each row gives a word and a nonnegative integer weight including multiplicities. A triple selects the middle letter opposite the hybrid. A quadruple selects the split between the first and last pairs. `fixed` is the total unavoidable disagreement from observations independent of the order. It defaults to zero.

```json
{"ports":["a","b","c","d"],"rows":[[["a","b","c"],5],[["a","c","b"],3],[["a","c","b","d"],7]],"fixed":2}
```

The [finite checks](checks/verification-results.json) compare literal graph restrictions with the distance formula, test the optimum against all permutations for both input formats and check the amplification inequalities.

## Lean and paper correspondence

The network representation is a cyclic word with fixed pendant attachments.
The paper gives its graph construction and pruning argument. The source proves
the explicit retained-word normal forms, weighted charging, Bellman optimality,
actual selected-taxon counting for the clone family, anchor repair and threshold
equivalence. It does not implement a generic graph-pruning/isomorphism library.

| Paper | Principal source declarations |
|---|---|
| Theorem 1, restriction and multiplicities | `cycle_word_pruning`, `path_word_pruning`, `port_deletion_commutes`, `quartet_types`, `four_port_multiplicity` and clone-family enumeration `rawDistance_eq_fullDistance` |
| Theorem 2, exact optimization | `cycle_charged_once`, `tree_charged_once`, `gall_route_eq`, `exact_gall_consensus`, `state_count` |
| Lemma 3, anchor unfolding | `repairRank_lt`, `repairRank_injective`, `repair_pair_loss`, `repaired_score_le` |
| Lemma 4, amplification | `rawDistance_eq_fullDistance`, `fullScore_expansion`, `remainder_le`, `residualCap_lt_square`, `fullScore_threshold_iff` |
| Theorem 5, hardness | `taxon_quartet_reduction` proves the explicit instance equivalence. Published Kemeny hardness and the polynomial size/verifier argument provide the complexity interpretation. |

The generic attachment multiplicities use weighted rows and the Cartesian-product
cardinality theorem. The explicit all-taxon subset expansion in Lean specializes
to the enlarged pendant groups used in the reduction. The paper bounds arithmetic operations.

## Local verification

The [independent statements](lean/palomar/GallConsensus/Challenge.lean) use the same definitions as the proof library. The [alignment](lean/palomar/GallConsensus/alignment.json) maps them to the paper.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/GallConsensus/comparator.json
```

## Scope

Lean minimizes weighted cycle and tree disagreements on a finite set of ordinary ports. The network interpretation uses the retained cyclic word and fixed pendants. The reduction counts actual taxon subsets for the replicated anchor and hybrid. The published Kemeny theorem, graph interpretation and polynomial bounds supply the complexity argument in the paper.

The [source discussion](SELECTION.md) distinguishes consensus from compatibility. Consensus across different trees of blobs or variable hybrid placements remains open here.
