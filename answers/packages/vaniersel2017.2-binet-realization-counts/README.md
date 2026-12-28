# Counting and sampling binary level-one networks from dense binet data

For every dense binary binet profile on $n$ labelled taxa, the full number of simple binary level-one realizations up to label-preserving isomorphism is computable in $O(n^2)$ tests and integer arithmetic operations. The count is zero exactly for incompatible profiles. A reduced series-parallel decomposition gives a uniqueness criterion and a uniform sampler.

[Paper](docs/paper.pdf) · [Source](docs/paper.tex) · [Formalization](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md) · [Source archive](palomar-source.zip)

## Counting and sampling

Use distinct string labels in `taxa`. Include every unordered pair once in `binets`. An entry `["a","b","T"]` is a tree binet. In `["a","b","R"]` the taxon `b` lies below the reticulation.

```sh
python3 -B solver.py examples/one-reticulation.json --samples 2 --seed 17
```

In the [example](examples/one-reticulation.json), the pairs among $a,b,c$ are tree binets and each of these taxa forms a reticulate binet with $d$ below the reticulation. The side assembly has $2^{3-1}3!=24$ choices and the bottom is forced. The output includes the count, uniqueness, reticulation count and sampled directed graphs. A seed reproduces the pseudorandom draws.

## Mathematical conventions

A prescribed pair gives a tree binet or a directed reticulate binet. Triangles are allowed and parallel arcs are excluded. The arithmetic bound uses an indexed pair table and unit-cost integer operations. Lean counts the full fibre of canonical root-component expressions under the recursive binet law. It proves the tree multiplicity, forest slot count, serial and parallel decomposition, word-fibre recurrence and continuation formula. The paper identifies expressions with networks and proves forest multiplicity, compression, recognition, cost and uniform generation.

Van Iersel, Moulton, de Swart and Wu pose the dense binet question and give the local pair law. Bouvel, Gambette and Mansouri describe the root components of level-one networks. See the [references](docs/paper.tex) and [Lean metadata](lean/palomar/BinetCounts/formalization.yaml).
