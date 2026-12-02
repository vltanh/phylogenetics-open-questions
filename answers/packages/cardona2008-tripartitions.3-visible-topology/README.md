# The topology determined by phylogenetic tripartitions

The [manuscript](docs/paper.pdf) ([TeX](docs/paper.tex)) gives an exact interpretation of equal unweighted **arc** tripartition sets and multisets for arbitrary rooted leaf-labelled DAGs. This is the tripartition convention in Section 3 of the original source and the comparison posed in [cardona2008-tripartitions.3](../../../questions/cardona2008-tripartitions.3.json), Section 10, p. 369. [Original article](https://doi.org/10.1016/j.mbs.2007.11.003)

Vertices on every root-to-leaf path for at least one leaf are visible. On them, contract the chains with identical reachable and mandatory leaf supports. The resulting classes retain both the reachability order and the root domination order, with leaves marked by name. Invisible vertices supply a family of ideals, each comprising the visible classes whose marked descendants they can all reach. Arc sets also record whether the root's class contains a nonroot vertex. Arc multisets give each class and ideal a weight equal to the total indegree of its original vertices.

Equality holds exactly when the corresponding labelled quotient structures are isomorphic. The paper gives a direct reconstruction by subset tests and examples with equal arc multisets but different original graphs. One pair of binary tree-child networks differs by which shortcuts are present. Another pair differs in reachability among invisible vertices.

The result uses the visible reachability order from network normalisation and retains the original domination order as well. Prior set-pair encodings reconstruct particular classes of networks, including compressed 1-nested networks. [Francis, Huson and Steel, §2](https://doi.org/10.1016/j.ympev.2021.107215), [Huber, Moulton and Spillner, Definition 3 and Theorem 12](https://doi.org/10.7155/jgaa.00633)

The [Python check](checks/verify.py) computes reachability and domination directly from graph arcs, verifies the formulas and recovers exact multiplicities on all 10,106 rooted topologically ordered DAGs through six vertices. It also verifies the two collision examples. [Check output](checks/results.json)

## Lean and Palomar

[Draft.lean](lean/TripartitionTopology/Draft.lean) represents the arbitrary finite rooted DAG and the two path relations directly. It states the two order formulas, the convex-chain lemma and both equivalence theorems. Four proof obligations are unfinished. The two examples are checked in Python.

The [standalone Palomar source archive](palomar-source.tar.gz) contains the [Challenge](lean/palomar/TripartitionTopology/Challenge.lean), [Solution](lean/palomar/TripartitionTopology/Solution.lean), [Comparator](lean/palomar/TripartitionTopology/comparator.json), [metadata](lean/palomar/TripartitionTopology/formalization.yaml), and the pinned Lake project. Lean compilation, kernel verification and Comparator execution are deferred.

Gabriel Cardona, Francesc Rosselló and Gabriel Valiente posed the question. The-Anh Vu-Le directed the work. OpenAI Codex developed the proofs, examples, executable checks and Lean draft.
