# Exact threshold sweep for Short Quartet Support

This package answers Warnow, Moret and St. John's request for generic speedups to SQS. The selector streams empirically short quartets through an edge-ordered threshold graph. It returns the same candidate as full enumeration, including equal-diameter failure ties, without knowing the candidate generator. When the threshold graph at selection is sparse with bounded degree and the number of candidates is fixed, sorting the pair distances dominates the work.

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Lean correspondence and scope](LEAN.md)
- [Standalone Palomar source](palomar-source.zip) and [checksum](palomar-source.zip.sha256)

Run python checks/verify.py for the exhaustive comparison and example families. The reference entry point is select(distances, candidates, infer=None) in checks/selector.py. Taxa are numbered from zero. TreeQuartets(n, edges).display supplies a candidate's quartet oracle from an unrooted edge list. The optional infer uses the original run's quartet tie rule. The bundled default selects the first four-point pairing on ties.

Lean compilation and Comparator were deferred. The pinned Solution contains six unfinished proofs.
