# A three-tree counterexample to level optimality of CASS

[Paper](docs/paper.pdf) · [Source](docs/paper.tex) · [Source conventions](docs/REPORT.md) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

**Claimed negative answer to `kelk2012.3`.** For the softwired clusters of three rooted binary trees on eight taxa, the minimum level is three. CASS and CASS-DC first succeed at budget four. The witness omits the cluster `{1,5}` from the published four-tree example of [Kelk, Scornavacca and van Iersel](https://doi.org/10.1109/TCBB.2011.128).

The obstruction concerns when the search collapses a cherry. After removing taxon 1, it treats taxa 3 and 4 as a single block. If allowed to keep them separate on the sequence `(1,5,dummy)`, the search can subdivide the edge entering taxon 3 and reconstruct the published optimum.

The [Lean theorem](lean/CassThreeTrees/Gap.lean) combines the binary input, graph optimum and first successful budget. The [independent check](checks/independent.py) creates the actual edges at every step and tries parent choices directly. Run `python3 -B checks/verify.py` to check the search, traces, diagrams and manuscript tables.
