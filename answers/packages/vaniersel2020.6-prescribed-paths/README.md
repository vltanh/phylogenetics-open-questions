# Realizing prescribed leaf-to-leaf path lengths in binary networks

**Claimed for vaniersel2020.6.** Given one integer path length per taxon pair, the algorithm returns a simple unrooted binary network satisfying every entry or reports infeasibility. The network may exhibit additional path lengths. Van Iersel, Moulton and Murakami pose this construction problem on pp. 28–29 and define the network on p. 4. [Original article](https://doi.org/10.1016/j.aam.2020.102075)

Theorem 1 bounds the number of vertices by the number of taxon labels plus seven times the total number of internal positions in the requested paths. Theorems 2 and 3 give necessary and sufficient tests, respectively, using prefix codes. With at least three taxa, every matrix with minimum off-diagonal entry at least twice the ceiling of the base-two logarithm of the number of other taxa, plus one, admits a direct construction in time linear in the sum of the entries. Theorem 5 classifies every three-taxon input by four elementary cases. The full decision procedure uses an exhaustive fallback. [Manuscript source](docs/paper.tex) · [PDF](docs/paper.pdf)

Chang, Cui, Yiu and Hon studied weighted, ultrametric one-articulated networks under a shortest-distance input promise. Our finite characterization addresses unit edges, arbitrary level, and one selected path per pair. The degree-completion construction uses the original authors’ convention allowing a cut edge with an unlabelled side. The paper leaves the decision complexity for binary-encoded inputs and realization under stricter topology restrictions open. [Published predecessor](https://doi.org/10.1089/cmb.2017.0148)

## Run the constructor

The program accepts a symmetric integral matrix in JSON, with zero diagonal. Its output gives integer-labelled vertices, graph edges and a path for each pair, or JSON null if no realization exists. The first vertices, numbered from zero, are the taxa in input order.

```sh
echo '[[0,3,4],[3,0,6],[4,6,0]]' | python checks/realize.py
python -B checks/verify.py
```

## Lean and verification

The standalone Lake project is in [lean](lean). Its seven draft targets have explicit unfinished proofs. The [source bridge and verification record](docs/AUDIT.md) maps each statement to the paper. The [Palomar configuration](lean/palomar/PathRealization/comparator.json) and [metadata](lean/palomar/PathRealization/formalization.yaml) accompany the sources. Lean compilation, the axiom audit and comparator were deferred.

## Attribution

Van Iersel, Moulton and Murakami formulated the question. Chang, Cui, Yiu and Hon supplied the earlier weighted result. The Formal Phylogenetics project supplied the catalogue and package conventions. OpenAI Codex (GPT-6) developed this manuscript, reference implementation, finite checks and draft Lean statements. Human mathematical review is pending.
