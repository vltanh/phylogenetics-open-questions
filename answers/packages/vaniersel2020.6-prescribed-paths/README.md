# Realizing prescribed leaf-to-leaf path lengths in binary networks

Given one integral path length per taxon pair, the exact procedure constructs a connected simple unrooted binary network realizing all entries or reports infeasibility. Every realizable matrix has a witness with at most the taxon count plus six times the total number of internal positions in its requested paths. Kraft row inequalities give a necessary test, and a prefix-code construction handles all sufficiently large entries in time linear in the sum of the demands. The manuscript gives an exact three-taxon classification. [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex)

Van Iersel, Moulton and Murakami pose the unit-edge construction problem in Section 6. Their Definition 2.1 permits a cut edge with all taxa on one side, which lets the construction complete degree-two vertices by attached caps. Their shortest-distance result applies at level one. Chang et al. give a weighted analogue under a shortest-distance promise from ultrametric one-articulated networks. [Original question](https://doi.org/10.1016/j.aam.2020.102075) · [Weighted result](https://doi.org/10.1089/cmb.2017.0148)

## Constructor

Supply a symmetric nonnegative integral JSON matrix with zero diagonal. The output gives graph edges and a path for each pair, or JSON `null` for infeasibility. Vertices numbered from zero up to the taxon count minus one are the input taxa. An entry prescribes the length of a simple path and permits additional paths of other lengths.

```sh
printf '%s\n' '[[0,3,4],[3,0,6],[4,6,0]]' | python checks/realize.py
python -B checks/verify.py
python -B checks/package.py --check
```

## Lean scope

Lean verifies both directions of the path-position equivalence, the connected subcubic core and the `n + 6P` bound after cubic completion. Partition enumeration, Kraft inequalities, prefix-code construction, runtime and the three-taxon classification are manuscript results. [Source and Lean scope](docs/AUDIT.md) · [Comparator](lean/palomar/PathRealization/comparator.json)
