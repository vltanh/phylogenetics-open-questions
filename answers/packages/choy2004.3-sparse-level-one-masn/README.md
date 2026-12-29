# Subquadratic maximum agreement for level-one phylogenetic networks

For two rooted binary level-one networks on $n$ integer-indexed labels, the maximum **topological agreement** score and a witnessing tree can be computed deterministically in $O(n^{5/3})$ time and space. This is a **Claimed** answer to the running-time question in [Choy et al., Section 5, page 146](https://doi.org/10.1016/j.entcs.2003.12.009), catalogue identifier `choy2004.3`.

The objective allows edge deletion followed by suppression, as in [Jansson and Sung, Section 1.1 and Lemma 9](https://www.df.lth.se/~jj/Publications/nested12_NTTCS2008_corrected.pdf). The direct-subgraph interpretation without further suppression can have a different optimum. The [paper](docs/paper.pdf) gives a separating example.

### Why the bound holds

Mark a small set of vertices so that each remaining vertex can reach at most one first mark. Keep the pairs touching a marked state or sharing a local label. An omitted pair can have positive score. Its optimal tree either descends to a marked row or column, or matches the closed branch of each network to a continuation in the other. Side maxima make each of these lookups constant time.

The [Lean development](docs/FORMALIZATION.md) proves the grammar, placement of marks, exact compressed table equations, existence of an optimal displayed tree and the charge bound $Q^3 \le 6464^3 n^5$. The paper gives the word-RAM implementation. A sparse alternative takes $O(n+K)$ time and space for $K$ state pairs with a common reachable literal.

### Example

Vertex indices are child-first. A network is a tuple of child lists, a leaf-to-label map and a root index. Use a common set of label indices beginning at zero. The example compares a gall with a cherry.

```python
from checks.agreement import Compressed

gall = ([(), (), (0,), (1, 2), (3, 2)], {0: 1, 1: 0}, 4)
cherry = ([(), (), (0, 1)], {0: 0, 1: 1}, 2)
answer = Compressed(gall, cherry)
score, tree = answer.result
assert score == 2 and set(tree) == {0, 1}
```

`python3 -B checks/verify.py` compares the [implementation](checks/agreement.py) with dense and sparse evaluation and with exhaustive switched trees. The program assumes valid networks.

### Materials

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Proof map](docs/FORMALIZATION.md), [scope](docs/REPORT.md) and [verification](docs/VERIFICATION.md)
- [Lean project](lean/README.md) and [Comparator configuration](lean/palomar/SparseMasn/comparator.json)
- [Standalone source archive](palomar-source.zip) and [checksum](palomar-source.zip.sha256)

The source archive contains the manuscript, Lean project and checks. From an extracted copy, `python3 -B checks/package.py --write --destination ../bundle` reproduces the archive outside the source tree.
