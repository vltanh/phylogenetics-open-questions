# Species-tree recovery from alignments and quartet laws under replacement transfer

This [partial answer](../../../questions/warnow2013.17.json) treats unrooted species-tree estimation in the absence of hybridization. A filter on neighbor-joining splits supplies short-edge contractions for bounded-rate reconstruction. The site requirement is polynomial at fixed model bounds for sufficiently small constant transfer rates.

Unweighted gene quartets in a donor-biased terminal window can have the same population law on different species trees at total intensity $\log 2$. With shared species-edge substitution rates, the vertical mismatch vector is the unique atom of the gene distribution. A pilot and validation rule consistently estimates the unrooted tree at any fixed finite intensity for independent Poisson replacement transfers with bounded rates. It allows transfers on internal branches. It can require very many loci when transfer is frequent.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source comparison](docs/PRIOR_WORK.md) · [Proof map](docs/REPORT.md) · [Lean source](submission.zip) · [Comparator](lean/palomar/TransferObservations/comparator.json)

Run the checks from the package root.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/package.py
python3 -B checks/verify.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/comparator.py
~~~

The [finite checks](checks/verify.py) include the pilot selection rule. The [proof map](docs/REPORT.md) identifies the stochastic hypotheses and the reconstruction steps supplied by the paper. General transfer mechanisms and unrestricted rooting remain open.
