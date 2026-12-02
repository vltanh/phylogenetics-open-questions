# The largest tripartition classes in binary tree-child networks

For fixed labels and $n\ge3$, the largest class of rooted binary tree-child networks with a common unweighted arc tripartition set or multiset has size $\exp(n\log n+O(n))$. The [manuscript](docs/paper.pdf) ([TeX](docs/paper.tex)) gives a common multiset for $(n-2)!$ pairwise nonisomorphic networks and an upper bound $2^{8n}(4n)^{n-1}$ for every class with a common set. This advances [cardona2008-tripartitions.1](../../../questions/cardona2008-tripartitions.1.json), the question about discriminatory power. [Original Section 10, p. 369](https://doi.org/10.1016/j.mbs.2007.11.003)

For $k=n-2$, the example has one fixed leaf-labelled reachability order with exactly $(k+1)!$ binary tree-child completions. Exactly $k!$ preserve its specified arc set, and those completions have identical arc multisets. Permuting shortcuts among the target reticulations yields the factorial class. For the upper bound, all vertices are visible. The tripartition set fixes their reachability order up to the lengths of chains with identical leaf supports. Once those lengths are fixed, the order fixes the Hasse arcs and each reticulation contributes at most one shortcut.

The result sharpens the original paper’s tree-child counterexamples. Its published positive theorem concerns networks with incomparable hybrid parents. This draft allows shortcuts and addresses the worst class size rather than the separate structural interpretation of equal tripartitions. The exact extremal binary sizes and weighted tripartitions remain open here. [Original Theorem 8 and Figure 12](https://doi.org/10.1016/j.mbs.2007.11.003), [Topological interpretation draft](https://github.com/vltanh/phylogenetics-open-questions/pull/1265), [Fuchs, Yu and Zhang, Theorem 1](https://doi.org/10.1016/j.ejc.2020.103278)

With arbitrary hybrid indegree and otherwise binary degrees, a fixed leaf set of any size at least four has an infinite arc-set class. The arc-multiset classes are individually finite, but their sizes are unbounded on those fixed labels. The same donor-chain construction gives a class of size $\binom{2m}{m}$ by dividing $2m$ donors evenly between two target reticulations.

The [Python check](checks/verify.py) enumerates possible additional arcs for the fixed order through eight taxa and computes the resulting reachability, domination and indegrees. It verifies 5,040 valid completions at eight taxa, of which 720 share the specified set and multiset. A separate check on four taxa verifies the unbounded-indegree construction through five donors per target. [Check output](checks/results.json)

## Lean and Palomar

[Draft.lean](lean/TripartitionFibres/Draft.lean) defines the graph class and builds the exact family. It states the completion correspondence, the common-set and common-multiset tests, the explicit factorial lower and finite upper bounds, and the two unbounded-indegree conclusions. The paper’s logarithmic asymptotic follows from these bounds and Stirling’s formula. Seven Lean proofs are unfinished.

The [standalone Palomar source archive](palomar-source.tar.gz) contains the [Challenge](lean/palomar/TripartitionFibres/Challenge.lean), [Solution](lean/palomar/TripartitionFibres/Solution.lean), [Comparator](lean/palomar/TripartitionFibres/comparator.json), [metadata](lean/palomar/TripartitionFibres/formalization.yaml), and the pinned Lake project. Lean compilation, kernel verification and Comparator execution are deferred.

Gabriel Cardona, Francesc Rosselló and Gabriel Valiente posed the question. The-Anh Vu-Le directed the work. OpenAI Codex developed the proofs, executable checks and Lean draft.
