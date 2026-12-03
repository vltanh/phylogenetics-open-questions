# Worst-case initialization of FastTree's top-hit lists

Draft resolution of the worst-case reading of [fasttree.1](../../../questions/fasttree.1.json). Distinct, gap-free nucleotide alignments can force FastTree 1.0 to scan every leaf against every leaf, giving `Θ(N²L)` distance work in the initializer. A greedy covering characterization explains when the faster bound is attained. On another family the first seed accepts a transfer whose output misses every true top hit of the recipient.

[Draft paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source audit](docs/SOURCES.md) · [Lean scope](docs/FORMAL_SCOPE.md) · [Palomar archive](submission/palomar-source.tar.gz)

Run `python checks/verify.py` for the exact finite checks and `python checks/package.py --check` for standalone source identity. The checker can also replay the seed scans and accepted transfers against the two pinned FastTree binaries. The upstream source files are referenced by URL and hash. Seven Lean proof targets remain unfinished and compilation was deferred.
