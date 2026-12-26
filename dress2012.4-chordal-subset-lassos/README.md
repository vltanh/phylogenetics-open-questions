# Chordal subset lassos for a fixed binary tree

**Question:** `dress2012.4`

**Status:** **Partial** answer to the original question; claimed all-size characterization of chordal observation graphs. Lean is a source-reviewed, uncompiled draft.

For a fixed binary phylogenetic tree and a chordal graph of observed leaf pairs, the usual local branch-pair coverage condition is equivalent to a triplet cover, an edge-weight lasso, and a strong lasso. Every such cover contains a shellable strong lasso of the minimum size `2n−3`.

The reference algorithm recognizes this class, extracts the selected observed pairs, provides one actual support triple per interior, and emits a complete distance-filling order. For `k` input subsets it takes `O(n² + k + Σ|Xᵢ|²)` time and `O(n²)` space. Empty and duplicate subset records are included in the input cost. The tree is part of the input; numerical completion assumes exact distances from that tree.

An infinite family of quartet observations demonstrates that coverage without chordality can fail even to determine edge weights. The general nonchordal and nonbinary questions remain open here.

## Contents

| File | Purpose |
|---|---|
| [docs/paper.pdf](docs/paper.pdf), [docs/paper.tex](docs/paper.tex) | Draft paper, proofs, and explicit formal boundary |
| [lasso.py](lasso.py) | Exact recognition, tight extraction, and distance completion |
| [checks/verify.py](checks/verify.py) | Exhaustive graph checks and uniform-family fixtures |
| [lean/ChordalLassos](lean/ChordalLassos) | All-size branch, shelling, and four-point source proofs |
| [lean/palomar/ChordalLassos](lean/palomar/ChordalLassos) | Independent Challenge, Solution, comparator, and metadata |
| [SOURCE_AUDIT.md](SOURCE_AUDIT.md) | Original source, literature, and repository audit |
| [THEOREM_MAP.md](THEOREM_MAP.md), [TREE_INTERFACE.md](TREE_INTERFACE.md) | Exact paper/Lean correspondence and assumptions |
| [SUBMISSION.md](SUBMISSION.md) | Submission contents and remaining verification commands |
| [RESEARCH_CHECKPOINT.md](RESEARCH_CHECKPOINT.md) | Established results, rejected routes, and remaining work |

## Use

```python
from lasso import solve, complete

# Quartet tree 01|23; the entire quartet is observed.
tree = [(4, 0), (4, 1), (4, 5), (5, 2), (5, 3)]
certificate = solve(4, tree, [[0, 1, 2, 3]])
assert len(certificate["selected"]) == 5
```

`solve` returns `None` exactly for a chordal non-lasso. It raises `ValueError` for a nonchordal graph, whose status this algorithm does not decide. `complete(certificate, observed)` fills all pairs from values on the selected cords.

## Verification and prior work

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
python3 checks/source_audit.py
```

The exhaustive checks cover all 33,864 graphs on three through six labels and every unlabelled binary-tree shape in that range. All 1,549 positive certificates were independently checked for exact cardinality, median support, valid five-cord shelling, and completion of positive and zero-pendant metrics. Additional quartet chains reach 64 taxa; nonchordal quartet blowups reach 40 taxa.

Coverage necessity, shelling-to-lasso, the minimum dimension bound, chordal recognition, and earlier triplet-cover theorems are credited published results. The repository audit found no earlier fixed-tree chordal-cover characterization. This is a bounded novelty search, not a guarantee.

The Lean interface contains only two graph-independent binary-tree branch properties. The new coverage transport, triangle existence, tight shelling closure, and four-point distance uniqueness are proved from them. The graph-tree interpretation, standard chordal characterization, and final full-metric tree reconstruction are explicit external bridges. The uniform quartet obstruction is hand-proved; its perturbation identity is formalized.

**No Lean elaboration, kernel/axiom verification, Comparator, or NanoDa run has been performed.** The library and Solution contain no proof holes or custom axioms; Challenge holes are intentional submission targets. The package is ready for review and submission, but has not been submitted to Palomar. Prepared with OpenAI Codex assistance; no cited author endorsement or human peer review is implied.
