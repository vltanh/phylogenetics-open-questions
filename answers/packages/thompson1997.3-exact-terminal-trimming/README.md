# Constrained terminal trimming with Clustal X scores

[Thompson’s question](../../../questions/thompson1997.3.json) asks how to use its per-row low-scoring segment marks for end trimming. The draft turns those marks into signed end gains. The same sweep supports clipping biological termini in individual rows and deleting common terminal columns. It computes exact cuts subject to trusted anchor positions and a separate minimum retained-residue count for every row. A second result gives an optional complete-null rank test with exchangeable reliable-end controls.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Rational reference implementation](checks/terminal_trim.py) and [executable checks](checks/verify.py). Run the checks with Python 3.10 or later and the standard library.
- [Draft Lean project](lean/) and [standalone Palomar sources](lean/palomar/TerminalTrim/).

The implementation accepts the original Boolean mask as a row-by-column matrix. It can also calculate a leave-one-out score from caller-supplied weights and a signed substitution matrix. This rational scorer uses zero gap entries and omits Clustal X’s version-specific column occupancy scaling and display cutoff. Use the historical mask when those exact choices matter. The manuscript checks the original score and all-column versus per-row scope against the original paper, archived Clustal X, RASCAL, LEON, trimAl, CIAlign, Gblocks and BMGE. [Thompson et al., pp. 4878–4880 and p. 4882](https://doi.org/10.1093/nar/25.24.4876), [archived Clustal X scoring source](https://sources.debian.org/src/clustalx/1.83-4/xscore.c/#L855).

The optimizer guarantees the highest specified trimming score. Biological validation against structural annotations or downstream phylogenies remains open. The rank calibration bounds the chance of any clip when all ends are reliable and the joint target and control score distribution is exchangeable.

All five named Lean theorems have unfinished proofs. The proof targets cover the row occupancy limit, the exact and tie-resolved optimum, positive gain after an end charge, the rank count and the complete-null bound. Complexity counts apply to the prefix-array implementation. Lean compilation is deferred.

Thompson, Gibson, Plewniak, Jeanmougin and Higgins proposed the application and developed the original score. Codex supplied the cut algorithm, proofs, implementation and formalization draft under vltanh’s research direction.
