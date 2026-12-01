# A strict consensus from raw binary attributes

**Literature · buneman1971.2.** Buneman asked in 1971 how to recover trees and clusters from raw attributes. Binary perfect phylogeny and maximum character compatibility address this directly. Cherry's 2017 algorithm finds every maximum-compatible collection and returns its strict consensus. Bryant gave the two-tree bipartite maximum-weight independent-set construction, and Picard and Queyranne characterized all optimal source sides of a residual network. [Buneman, p. 394](https://homepages.inf.ed.ac.uk/opb/homepagefiles/phylogeny-scans/manuscripts.pdf) · [Cherry](https://doi.org/10.1186/s12859-017-1520-4) · [Bryant, ch. 6](https://doi.org/10.26021/2479) · [Picard–Queyranne](https://doi.org/10.1007/BFb0120902)

**Claimed extension.** For complete positive-weight binary columns, a single maximum flow and two residual searches classify every observed split as forced, optional or absent when the conflict graph is bipartite. If deleting a supplied set of k vertices makes it bipartite, at most 2ᵏ flows recover all statuses and one optimum tree. This can avoid enumerating exponentially many optimal sets. For a queried nontrivial split, observed or unobserved, we also give both constrained optimal scores and a sharp bound on the change in weights its status tolerates. [Draft paper](docs/paper.pdf) · [TeX](docs/paper.tex)

## Run from raw columns

From the package root, run the independent tests with Python 3.

```sh
python -B checks/test_backbone.py
```

Use the following from the package root in a Python session. Each column contains one binary entry per taxon, followed by a positive integer weight. Taxon zero orients the output clades. Returned bitsets encode the taxa on the side away from that anchor, with taxon i assigned bit i.

```python
from checks.backbone import reconstruct, split_scores

columns = [
    ([0, 0, 1, 1], 2),
    ([0, 1, 0, 1], 1),
]
answer = reconstruct(columns, 4)
assert answer["forced"] == {12}
assert answer["absent"] == {10}
assert split_scores(columns, 4, 12) == (2, 1)
```

The algorithm reports the strict consensus, an optimum example tree, every observed split's status and the number of flows. The automatic deletion-set heuristic can return a larger set than necessary. Supplying a smaller odd-cycle transversal can reduce the number of branches. Incomplete or genuine multistate attributes require a different compatibility criterion. The literature and paper discuss this distinction.

**Executable checks.** All simple graphs through five vertices under two weight assignments yielded 2,200 optimizer and status comparisons. On 320 raw matrices the reference evaluated 85,440 fully resolved labeled tree scores, checking the strict consensus, the displayed observed splits, both query-constrained optima and the returned hierarchies. [Code](checks/backbone.py) · [Independent explicit enumeration](checks/test_backbone.py)

## Lean and Palomar

**Lean verified.** All seven original targets pass the pinned build, target axiom audits, NanoDa and Lean. The enforcing whole-library audit checks 53 declarations with only standard axioms. Every original Lean source and configuration is byte-identical. Formal coverage includes optimality transfer under explicit realization hypotheses, residual closure extremals and membership, branch aggregation under an explicit decomposition hypothesis, the graph four-pattern encoding and scalar gap stability. Tree realization, flow/cut identities, branch decomposition, constrained score formulas, the norm perturbation estimate and running times are proved in the paper. [Library](lean/RawBackbone/Results.lean) · [Challenge](lean/palomar/RawBackbone/Challenge.lean) · [Solution](lean/palomar/RawBackbone/Solution.lean) · [Metadata](lean/palomar/RawBackbone/formalization.yaml) · [Credits](docs/CREDITS.md)

The standalone branch is `palomar/buneman1971.2-raw-attribute-backbone` and its Lean root is `lean/`.

[Source review and formal coverage](docs/VERIFICATION.md) · [Review packet](SUBMISSION.md) · [Checked standalone archive](submission.zip).
