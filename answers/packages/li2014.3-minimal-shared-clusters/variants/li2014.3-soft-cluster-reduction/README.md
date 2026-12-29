# Minimum common soft clusters and longest reduction sequences

[Paper](docs/paper.pdf) · [LaTeX](docs/paper.tex) · [Theorem map](docs/theorem-map.tsv) · [Scope](COVERAGE.md) · [Sources](RESEARCH.md) · [Verification](docs/AUDIT.md)

**Claimed resolution of `li2014.3`.** Given $q$ complete rooted phylogenetic trees on the same $n$ distinct labels, find a smallest group of sibling subtrees with the same descendant labels in every tree. Replace it by one leaf and continue. The algorithm uses $O(qn^2)$ indexed time and space for the entire sequence, with no bound on the degrees of soft multifurcations.

The search lists every initial inclusion-minimal group and can minimize a sum of nonnegative label weights. Every run that chooses an inclusion-minimal group at each step has maximum length. A legal run with $d$ nonminimal choices loses at least $d$ steps. Length includes the final reduction to one leaf.

## Inspect a reduction

Use Python 3.10 or later. The solvers and mathematical tests use the standard library.

```sh
python3 -B checks/pairs.py checks/example.json
python3 -B checks/solve.py checks/example.json
python3 -B checks/verify.py
```

Each input leaf is a string. A list of children specifies an internal node. In [the example](checks/example.json) the groups `["a", "b"]` and `["e", "f"]` are both minimal, and neither occurs as a node cluster in either tree.

[The pair solver](checks/pairs.py) returns [a sequence with witnesses](checks/pair-output.json). Within `reductions` each `selected` list uses current numeric labels. Initial labels index `taxa` from zero. A fresh `new_label` stands for the chosen group, and the step's `taxa` lists its original descendants. For each input tree, `sibling_groups` gives the current labels below each chosen child of one parent. An optional `weights` object assigns a nonnegative integer to each original label for the initial minimum-weight query. The sequence always minimizes current cardinality at each step.

[The worklist solver](checks/solve.py) computes closures by absorbing crossed input sets. Its [output](checks/example-output.json) expands the reductions to original labels. Tied runs can differ in their groups and their order.

## Proof and verification

The [Lean library](lean/SoftCluster.lean) proves the sibling-union criterion, least stable closure, exchange, quotient transport and optimality, including the fixed graph characterization and a quantitative loss bound. The manuscript gives the auxiliary graph construction and amortized cost analysis. The Python programs have independent checks.

**AI reviewed and Lean verified.** The [audit and replay instructions](docs/AUDIT.md) cover the [Challenge](lean/palomar/SoftCluster/Challenge.lean), [Solution](lean/palomar/SoftCluster/Solution.lean), [Comparator configuration](lean/palomar/SoftCluster/comparator.json) and [metadata](lean/palomar/SoftCluster/formalization.yaml). The [source archive](palomar-source.zip) includes the paper and the pinned project. The [checksum](palomar-source.zip.sha256) and [manifest](MANIFEST.sha256) cover the distributed files.
