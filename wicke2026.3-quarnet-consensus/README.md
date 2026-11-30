# Exact and hard quarnet consensus inside one blob

**Question `wicke2026.3`: Partial. Scoped results: Claimed.**

This directory gives an exact algorithm and a four-input hardness result for
quarnet consensus inside a single level-1 blob. All inputs and candidates have
the same pendant subtrees, tree of blobs and hybrid attachment. Their cyclic
attachment order may vary. The objective counts disagreements on **every actual
four-taxon set**, using the triangle-free quarnet convention of
[Squirrel](https://doi.org/10.1093/molbev/msaf067).

The [paper](docs/paper.pdf) contains the mathematical arguments. The Lean project
contains complete, source-reviewed proof drafts with no admissions in the
development or Solution. **Lean compilation, executable axiom auditing and
Comparator/NanoDa have not been run.** The intentional holes are confined to the
independent Palomar Challenge. This is a submission package, not a claim that
Palomar has accepted or checked it.

## Results

| Result | Content |
| --- | --- |
| Restriction formula | Repeated attachment ports contribute no disagreement. Four distinct ports contribute a middle-port discrepancy if the hybrid is present, or a first-two/last-two split discrepancy otherwise. Attachment multiplicities are products of taxon-group sizes. |
| Exact algorithm | A subset dynamic program finds the optimum in `O(M d^4 + d^4 2^d)` arithmetic operations for `M` inputs and `d` nonhybrid attachments. It also handles nonnegative integer-weighted quarnet frequencies, including incompatible observations. |
| Hardness | The decision problem is NP-complete even for four valid input networks sharing the tree of blobs and hybrid attachment. This is hardness of the **constrained candidate problem**. |

The algorithm charges each hybrid-containing quarnet when its middle ordinary
port is appended, and each tree quartet when its second ordinary port is
appended. Thus the already placed set determines every next insertion cost.
The theoretical working memory is `O(d^4 + 2^d)` with streamed cost-table
preprocessing. The Python prototype retains its input rank maps, adding `O(Md)`.

The hardness proof reduces four-ranking Kemeny consensus. Two pendant groups,
the hybrid group `H` and an ordinary anchor group `O`, have `K` actual leaves
each. For `m` variable attachments and `M` rankings, put

```text
K = 2M C(m,3) + M C(m,4) + 1
R = M (2K C(m,3) + C(m,4)) < K².
```

The full score is `K² × anchor_score + residual`, with residual between `0` and
`R`. A candidate may place `O` anywhere. Writing its order as `L,O,R`, unfolding
it to `O,R,reverse(L)` never increases the anchor score: same-side pairs retain
their answer, while opposite-side pairs previously disagreed with every input.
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
labels, optional positive integer `sizes`, and optional positive integer
`hybrid_size`. It returns an optimal port order, full taxon-quartet disagreement
score, number of states, and number of taxa. The hybrid port is implicit.

The saved independent check run has 906 literal mixed-graph restrictions, 582
graph-pair distance comparisons, 18 exhaustive median comparisons through seven
ordinary ports, 1,740 anchor-repair cases and eight complete reduction instances.
See [verification details](VERIFICATION.md) and
[saved counts](checks/verification-results.json). These finite checks supplement
the uniform arguments.

## Lean and paper correspondence

The network representation is a cyclic word with fixed pendant attachments.
The paper gives its graph construction and pruning argument. The source proves
the explicit retained-word normal forms, weighted charging, Bellman optimality,
actual selected-taxon counting for the clone family, anchor repair and threshold
equivalence. It does not implement a generic graph-pruning/isomorphism library.

| Paper | Principal source declarations |
| --- | --- |
| Theorem 1: restriction and multiplicities | `cycle_word_pruning`, `path_word_pruning`, `port_deletion_commutes`, `quartet_types`, `four_port_multiplicity`; clone-family enumeration `rawDistance_eq_fullDistance` |
| Theorem 2: exact optimization | `cycle_charged_once`, `tree_charged_once`, `gall_route_eq`, `exact_gall_consensus`, `state_count` |
| Lemma 3: anchor unfolding | `repairRank_lt`, `repairRank_injective`, `repair_pair_loss`, `repaired_score_le` |
| Lemma 4: amplification | `rawDistance_eq_fullDistance`, `fullScore_expansion`, `remainder_le`, `residualCap_lt_square`, `fullScore_threshold_iff` |
| Theorem 5: hardness | `taxon_quartet_reduction` proves the explicit instance equivalence; published Kemeny hardness and the polynomial size/verifier argument provide the complexity interpretation. |

The generic attachment multiplicities use weighted rows and the Cartesian-product
cardinality theorem. The explicit all-taxon subset expansion in Lean specializes
to the two enlarged pendant groups used in the hardness reduction. The formal
Bellman result concerns the recurrence and its optimum; Python machine-time
analysis is in the paper.

## Palomar package

Following `fischer2025-perfect.3-fixing-taxon-extremum`, the project is in `lean/`,
the manuscript is in `docs/`, and the submission files are in
[`lean/palomar/GallConsensus/`](lean/palomar/GallConsensus/):

- `Challenge.lean` imports only Mathlib, copies the statement definitions and
  states 19 targets with intentional holes.
- `Solution.lean` states exactly those targets and proves them from the local
  development, without importing Challenge.
- `comparator.json` allows only the standard axioms `propext`, `Quot.sound` and
  `Classical.choice`, with NanoDa enabled. This is an allowlist, not an executed
  axiom audit.
- `formalization.yaml` follows the official v0.4 schema and records the review
  and compilation status. `alignment.json` maps all 19 targets to the paper.

Lean and Mathlib are pinned to `v4.37.0-rc1`; the manifest records immutable
dependency revisions. Submission project path:
`wicke2026.3-quarnet-consensus/lean`.

The following are **future external verification commands**, not checks run for
this draft:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/GallConsensus/comparator.json
```

## Prior work and remaining question

The [selection audit](SELECTION.md) records the repository-history and literature
screen. No earlier attempt at `wicke2026.3` was found. The earlier repository
[PR 49](https://github.com/vltanh/phylogenetics-open-questions/pull/49) studies
anchored-quarnet compatibility via Betweenness, a different objective. Squirrel
already optimizes a weighted consistency score; the quarnet objective itself is
not claimed as new. The full Wicke preprint was inaccessible during the audit;
the catalogue question, author abstract and software repositories were used.

The broader question of consensus across different trees of blobs, unknown
hybrid attachments or higher-level blobs remains open here. A multiblob
decomposition is parked pending a separate quartet-center proof. This work does
not establish hardness for unrestricted-candidate network medians.

OpenAI Codex developed the arguments and drafts at the maintainer's request;
separate agents reviewed the main proof and source correspondence. No human
peer review or source-author endorsement is claimed.
