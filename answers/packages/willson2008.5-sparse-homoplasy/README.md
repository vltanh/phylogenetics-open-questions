# Recovering networks and ancestral genomes with sparse normal-vertex homoplasy

Willson's network and ancestral-genome reconstruction allows losses at hybrids. This draft also permits a bounded number of unknown exceptional sites with repeated gains and reversals on arcs entering normal vertices. With repeated clean origin and hybrid-loss witnesses, a frequency filter followed by Willson's peeling recovers the network. Disjoint normal child paths give exact ancestral calls from the full input. Examples show sharp thresholds for clean topology witnesses and for ancestral calls on a known tree.

- [Paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and prior work audit](SOURCE_AUDIT.md)
- [Draft Lean statements](lean/SparseHomoplasy/Main.lean)
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Run `python3 -B checks/verify.py` from the package directory. The CLI reads one JSON object from standard input. Supply `samples` as a map from observed labels to lists of root-relative mutated site IDs, `root` as its observed label, and the nonnegative integers `exceptional_sites`, `extra_gains` and `losses`. Optional `sites` lists all sites, including invariant all-zero columns. The output contains `arcs`, the observed `labels` on integer vertex IDs, reconstructed `genomes` as sets of positively called site IDs, and `unresolved` site IDs by vertex when neither local certificate applies. The topology routine uses the manuscript's repeated clean witness promise and the source topology assumptions. The executable checks include trees, reticulate networks and finite budget cases.

The eight Lean targets have explicit unfinished proofs. The standalone archive pins all dependencies. Lean and Comparator compilation were deferred.
