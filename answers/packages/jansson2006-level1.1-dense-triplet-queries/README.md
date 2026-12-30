# Dense triplet consistency and cubic query complexity

For a dense set of rooted triplets, Jansson, Nguyen and Sung proved that
FastGalledNetwork constructs a consistent binary level-one network or
rejects the input in cubic time. The manuscript proves a matching
lower bound for bounded-error randomized decision when each query reads
one cell of a table that specifies one resolution per triple.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Published upper bound](https://doi.org/10.1137/S0097539704446529)
- [Lean proof alignment](lean/palomar/TripletQueries/formalization.yaml)

Run Lake in the Lean project with the pinned toolchain.

~~~sh
cd lean
lake build
~~~

Lean verifies the five-taxon witness and obstruction, the cross-block
cell count, transcript agreement and the randomized query bound
for a supplied sensitive family. The manuscript proves how to
construct that family for every size by assigning marker leaves
and restricting an edited table to five taxa. Its coupling
argument allows random tapes and almost-sure stopping.
