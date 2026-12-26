# Recognizing flat split systems in polynomial time

[Moulton’s recognition problem](../../../questions/bordewich2020.14.json) is in P. The [manuscript](docs/paper.pdf) gives the construction and complexity analysis. See the [source](docs/paper.tex) and the [graph theorem](https://doi.org/10.1137/19M1263789).

## Recognition

For each candidate taxon, called the anchor, take the side of every split that excludes it. In the resulting incidence matrix, seek independent row and column orders that avoid the submatrix `[[0,1],[1,0]]`. Such orders exist for some anchor exactly when the split system is flat.

The algorithm connects ordered row pairs to ordered column pairs whenever they form an identity submatrix in the indicated orders. An anchor fails if a pair and its reversal belong to the same connected component. This is the invertible-pair test of Hell, Huang, Lin and McConnell. It costs O(1 + m² + n² + m²n²) basic operations per anchor on an explicit matrix with m rows and n columns. Testing an unsigned hypergraph for an ABA-free order requires a single matrix test, answering [Problem 17 of Damásdi et al.](https://doi.org/10.46298/dmtcs.14610).

## Reproduce

Each split is represented by either nonempty proper side on labels from 0 through n minus one. The default method prints the decision and a successful anchor when one exists. The example omits the singleton split at label 3.

```sh
echo '{"n":4,"splits":[[0],[1],[2],[0,1],[0,2],[1,2]]}' | python3 checks/recognize.py
python3 -B checks/verify.py
cd lean
python3 scripts/sync_challenge_defs.py --check
lake build
lake env lean scripts/Audit.lean
```

The optional `--method order` returns a taxon permutation and orientation bits by exhaustive search. The options `--method circuits` and `--method deficit` search for signed circuits or a full extension. The [test suite](checks/verify.py) checks every family through five taxa against reduced sequences of adjacent swaps. It compares the unsigned test with direct permutations of every four-by-four Boolean matrix, including duplicate and constant rows.

## Proof guide

- [Orders](lean/FlatRecognition/Orders.lean) proves the matrix condition and duality. [Anchor](lean/FlatRecognition/Anchor.lean) proves the block rotation that removes the orientation choices.
- [Swaps](lean/FlatRecognition/Swaps.lean) and [Bridge](lean/FlatRecognition/Bridge.lean) prove the allowable-sequence equivalence and `polynomial_reduction`. [Links](lean/FlatRecognition/Links.lean) relates the ordered-pair graph to the decision.
- [Parity](lean/FlatRecognition/Parity.lean) identifies all signings with functions from connected components to bits. [Graph](lean/FlatRecognition/Graph.lean) and [Cycle](lean/FlatRecognition/Cycle.lean) handle graph inputs with opposite taxa.
- [Completion](lean/FlatRecognition/Completion.lean) identifies the local circuit test and proves the induction for neighboring topes. The [definitions](lean/FlatRecognition/Defs.lean) specify the imported mathematical hypotheses `completionLaw`, `circuitLaw` and `wallLaw`.

Lean proves the reduction from allowable sequences to anchored Slash-free matrices in both directions and verifies the obstruction by a path to a reversed pair. The executable decision criterion uses the sufficient direction of the published invertible-pair theorem as a hypothesis. The optional circuit and deficit criteria use explicit assumptions on full extensions, orthogonality and connectivity. The paper gives the geometric interpretation and running times.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness. The [comparison configuration](lean/palomar/FlatRecognition/comparator.json) lists the targets. The [statement map](lean/palomar/FlatRecognition/formalization.yaml) relates them to the manuscript.
