# Counting TreeNet reconciliations on a fixed species network

Given an event-labelled gene tree and an arbitrary species network, one can **count all TreeNet-reconciliation maps in polynomial time**. A positive count answers the decision problem in Section 10 of Hellmuth, Huber and Moulton (2019). The algorithm uses `O(g h²)` arithmetic operations for a gene tree with `g` vertices and a host with `h` vertices and arcs together. It can also return a particular map. [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question and Definition 2](https://doi.org/10.1007/s00285-019-01414-8)

At a candidate speciation vertex, a compatible assignment fails precisely when every selected child image can be reached through only the same single network child. The complete set of assignments factors across the gene children. Each bad singleton class also factors, and the bad classes are disjoint. This gives an exact subtraction formula even on a nonbinary network in which paths separate, reconverge, and eventually reach the same species. A duplication may occupy either of two parallel arcs. Those parallel arcs still lead to just one child vertex for the separation test.

## Software

The [solver](checks/reconcile.py) requires only Python's standard library. Host vertices can have arbitrary hashable names; host arc IDs are their zero-based input positions. Supply a tree with a chosen species for every leaf and a speciation or duplication at each internal vertex. Multiple child occurrences may have the same species. The optional witness maps the empty tuple (the root) and each tuple of zero-based child indices to its host location.

```python
from checks.reconcile import Gene, count_reconciliations

vertices = ["r", "s", "A", "B"]
arcs = [("r", "s"), ("s", "A"), ("s", "B")]
gene = Gene.speciation(Gene.leaf("A"), Gene.leaf("B"))
result = count_reconciliations(vertices, arcs, gene, witness=True)
assert result.count == 1
assert result.witness[()].identifier == "s"
```

The counting routine accepts all source phylogenetic hosts. On general acyclic multigraphs it also accepts an optional `speciation_vertices` list. Count arithmetic uses at most `O(g log(h+1))` bits per operand. With schoolbook multiplication, `O(g³ h² log²(h+1))` bit operations suffice for that arithmetic. The RAM analysis uses indexed labels; the convenience interface indexes hashable names first. Witness traceback uses explicit tuple addresses and can take an additional quadratic number of index writes in a deep gene tree.

```sh
python checks/verify.py
```

The independent path-and-assignment oracle verifies 10,563 count-and-witness cases, including exhaustive small DAGs, seeded multigraphs, equal child images, reconvergence and parallel arcs. [Independent tests](checks/verify.py)

## Lean and Palomar

The [Mathlib-only Challenge](lean/palomar/TreeNet/Challenge.lean) gives all definitions needed to inspect the results. Its `Literal` predicate uses labels, paths with separated child vertices, and comparisons of every proper ancestor pair. The [Solution](lean/palomar/TreeNet/Solution.lean) supplies the following proofs for every finite ranked DAG and every such gene tree. The source's phylogenetic networks and gene-to-species labels are special cases.

| Compared theorem | Conclusion |
|---|---|
| `conditioned_count` | Each cell is the cardinality of the literal maps with that root image. |
| `exact_count` | The sum of all root cells counts the distinct literal maps. Each map is counted once regardless of the number of witnessing routes. |
| `recognizes` | Positivity of the root sum is equivalent to existence of a literal map. |
| `assignment_bound` | The root sum is at most `h^g`. |

The recurrence, finite counting identities, all-ancestor equivalence and numerical bound are formalized. The operation count and its implementation-level bit cost are proved in the paper. [Proof correspondence](docs/REPORT.md) · [Credits](docs/CREDITS.md) · [Formalization metadata](lean/palomar/TreeNet/formalization.yaml)

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
python scripts/sync_challenge.py
lake env lake comparator --config=palomar/TreeNet/comparator.json
```

The selected project uses Lean 4.37.0-rc1 and its matching Mathlib revision. The hosted registry workflow for a pinned repository snapshot is separate from the local comparison. To regenerate the manuscript, run `pdflatex -halt-on-error paper.tex` twice inside `docs/`.
