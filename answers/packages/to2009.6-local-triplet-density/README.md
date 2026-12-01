# Local density for rooted triplet compatibility

To and Habib ask whether density can be relaxed while retaining polynomial construction of a consistent network at each fixed level. Their 2012 journal version repeats the question. This package covers `to2009.6` and its duplicate `habib2012.5`.

The minimum feasible level is the maximum of the minima over the biconnected blocks of the taxon co-occurrence graph. Completing only the missing triples within each block gives the algorithm. Conversely, for every fixed positive level and every fixed ε > 0, instances with at most n^ε missing triples can still be NP-hard.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Evidence and formal gaps](docs/REPORT.md) · [Original sources](docs/CREDITS.md)

`checks/density.py` implements block finding, completion and witness assembly with a dense solver supplied by the caller. Run `python3 checks/verify.py` for the independent small-network checks. The Lean and Palomar draft is under `lean/`, with nine explicit unfinished proofs. Compilation is deferred.
