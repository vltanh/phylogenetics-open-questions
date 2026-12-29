# vaniersel2020.2 · Distinct path lengths and identification at level two

The sets of distinct inter-taxon path lengths determine a binary unweighted level-two network. Their minima and maxima give exactly the input to the published extremal identification theorem. The manuscript develops three quantitative consequences of this observation. [Original question](https://arxiv.org/abs/1910.13853) · [Published identification theorem and discussion of two-attachment blobs](https://arxiv.org/abs/2101.08580) · [Manuscript](paper.pdf)

- At any common error radius strictly below half an edge, it suffices to observe each endpoint to that accuracy. All interior values can be missing. Two explicit three-taxon networks show failure at radius one half even with exact longest distances.
- For every $m\ge0$, there are $4^m$ pairwise label-nonisomorphic networks on $m+2$ taxa sharing the entire longest-distance matrix. Each core has three bridge attachments. Within this labelled family, the shortest-distance rows at its two terminal leaves recover every core.
- With balanced cores, exactly $4^m$ vertex-simple paths join those terminals. Their length set is $\{3m+1+2j:0\le j\le m\}$. This measures how much duplication an expanded multiset can contain.

## Proofs and replication

Run the following from this directory.

```sh
lake build
lake env lean Audit.lean
python3 verify.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

| Lean file | Main conclusion |
| --- | --- |
| BridgePaths.lean | Equivalence with Mathlib simple paths, decomposition of every path across a bridge, and additivity of attainable extrema. |
| ThetaPorts.lean | A proved-complete finite path enumerator and all local port-to-port extremes. |
| CaterpillarNetworks.lean | Graphs and marked leaves for all words, literal extremal distances and recovery from the two specified rows. |
| NetworkClass.lean, BinaryDegrees.lean | Connectivity, level at most two, deletion connectivity within each core, injective labels, and degrees one and three. |
| Ambiguity.lean | Exact family cardinality and equivalence between equality of words and label-preserving graph isomorphism. |
| SerialSpectra.lean | Bijection of individual paths across a bridge, $4^m$ terminal paths and their complete arithmetic progression of lengths. |
| RobustSupport.lean | Sharp two-radius endpoint stability, the transfer from published identification, and a literal ambiguity example at half an edge. |

The positive identification statements quantify the endpoint injectivity theorem as an explicit premise. The graph families, their distances and the error counterexample are unconditional. The Python check enumerates all paths on all 341 graphs through four cores and checks the bridge splits and decoding independently. [Lean dependency queries](Audit.lean) · [Manuscript source](paper.tex)
