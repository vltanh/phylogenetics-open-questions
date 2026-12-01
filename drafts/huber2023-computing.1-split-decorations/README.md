# Taxon splits and local orders for network encodings

**Claimed** for `huber2023-computing.1`. The question asks for characterized representations of network classes beyond compressed 1-nested networks. [Huber, Moulton and Spillner, Section 6, p. 560](https://doi.org/10.7155/jgaa.00633).

Our manuscript gives the multiset extension of the published test for tree-child path vectors, a constructive split-system encoding for simple unrooted networks of level at most two, an exact rank enumeration over each prescribed split system in the binary class, and an extension by bounded generators to simple nonbinary unrooted and directed networks of any fixed level. The binary graph requires named leaves of degree one, internal vertices of degree three and at least two taxa. Serial two-port blobs are allowed. The paper separates the newer constructions from the reduced tree-child vector test, expanding covers of normal networks and earlier level-two generator enumeration.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and theorem references](docs/CREDITS.md)
- [Checks and Lean proof status](docs/REPORT.md)
- [Palomar source project](lean/palomar/SplitDecorations/formalization.yaml)

## Binary split code

Graphs are simple and undirected. The ordered array of leaves determines the taxon indices. For taxon set indices starting at zero, a mask uses bit `1 << i` for taxon `i`. Each split is represented by its side away from taxon zero. The data in `nodes` record the taxon partition at each nonsingleton clade and its point, cycle or theta decoration. Each entry in `diamonds` records the positive number of two-port diamonds along one split. Omitted counts are zero.

```sh
python algorithm/splits.py decode algorithm/example.json > graph.json
python algorithm/splits.py encode graph.json
python algorithm/splits.py count algorithm/example.json --rank 6
python checks/verify.py
python checks/mu.py
```

The count lists rank coefficients beginning at zero. The example gives `[0, 3, 27, 54, 258, 279, 1143]`. The Python module in [algorithm/mu.py](algorithm/mu.py) expands a supplied reduced tree-child realization to a specified vector multiset.
