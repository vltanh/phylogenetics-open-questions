# Recovering the cut-arc decomposition from trinets

The draft reconstructs the cut-arc tree of a recoverable rooted binary network from its complete induced trinet table. It recovers the multiplicity of cut arcs with the same downstream leaf set, the ordered shape of each one-exit component, and the local restrictions of every branching component. Components with two or three exits are recovered in full. Four-exit examples can have identical local trinets and different unlabelled shapes. [Manuscript](docs/paper.pdf) · [Original question and decomposition theorems](https://doi.org/10.1007/s00285-013-0683-5) · [Parity counterexamples](https://doi.org/10.1093/sysbio/syu076)

The public `decompose(trinets)` function accepts a complete dictionary keyed by three-label frozensets, with a `Network(root, arcs, leaves)` as each value. Local restrictions are indexed by representative labels and accompanied by the representative-to-exit map. The code expects normalized inputs with at least three leaf labels.

Lean proves the finite pair-closure algorithm, nested path-hull restriction before normalization, and the minimum trace and maximum suffix identities used in the decoder. The network-specific witness and normalization arguments are manuscript results. [Verification scope](docs/REPORT.md)

Run the checks from this directory.

~~~sh
python -B code/check.py
python -B code/independent.py
python -B code/package.py --check
sha256sum -c palomar-source.zip.sha256
~~~

[TeX](docs/paper.tex) · [Credits](docs/CREDITS.md) · [Standalone source archive](palomar-source.zip)
