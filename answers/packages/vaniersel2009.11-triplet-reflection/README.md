# Exact rooted triplet reflection

The algorithm decides whether a rooted binary phylogenetic network displays exactly the prescribed outgroups on every triple. It also reconstructs a network when one exists. The search has a finite frontier bound even when the network level is unrestricted. The paper gives a PSPACE upper bound and an exact algorithm parameterized by the number of ambiguous triples.

This resolves the exact-recognition question in the 2009 paper. Van Iersel and Kelk's earlier algorithm gives a polynomial-time construction for each fixed level. The unrestricted complexity question in their 2011 paper receives a partial answer because the matching lower bound remains open. [Van Iersel et al. (2009)](https://doi.org/10.1109/TCBB.2009.22) · [Van Iersel and Kelk (2011)](https://doi.org/10.1007/s00453-009-9333-0)

The [paper](docs/paper.pdf) proves the network equivalence, the finite witness bound, the anchor reduction, and the complexity bounds. The Lean project verifies 36 statements on the exact row transitions and acceptance predicate, acyclicity of decoded constructions, and the termination, size and width bounds for the anchor reduction.

## Construct a network

Run this example from the extracted package.

~~~sh
PYTHONPATH=algorithm python3 - <<'PY'
from reflection import construct_network

taxa = ("a", "b", "c")
profile = {taxa: {"a", "c"}}
print(construct_network(taxa, profile))
PY
~~~

The profile maps each sorted triple to its nonempty set of outgroups. Taxon labels must be distinct and sortable. The result gives the leaf order, the root vertex, and the directed arcs. An infeasible profile returns None. The Python implementation uses breadth-first search to recover a witness. The paper's space bound uses reachability with a step budget.

## Verify the package

~~~sh
sha256sum -c submission.sha256
sha256sum -c MANIFEST.sha256
cd lean
lake exe cache get
lake build
lake comparator --config=palomar/TripletReflection/comparator.json
~~~

The [source archive](submission.zip) contains the algorithm, paper, and pinned Lean project. The [formalization metadata](lean/palomar/TripletReflection/formalization.yaml) lists the scope of each theorem.
