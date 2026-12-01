# Partial · Frequency distances in Felsenstein’s likelihood

Felsenstein asked which frequency distance, used in place of the Brownian squared difference, best recovers the correct maximum-likelihood tree. The answer can depend on the initial frequency even for one locus on three contemporaneous populations. [Original question, pp. 487–489](https://pmc.ncbi.nlm.nih.gov/articles/PMC1762641/)

- **A calibrated triplet has a sharp optimum.** The inserted Brownian likelihood selects the closest pair. At specified finite-state drift parameters, a pair likelihood ratio recovers exact ML. A metric built from this ratio agrees with exact ML on every triple of distinct observations. Every positive zero-diagonal distance must instead select the identical pair when two observed counts coincide. The resulting optimality bound is attainable.
- **Two named methods reverse.** At six gene copies and split ages two and one generations, the Cavalli-Sforza–Edwards measure wins at starting count one, while Kurczynski’s wins at count three. This holds for both true-topology success and agreement with a maximum-likelihood winner.
- **Profiling still permits a reversal.** With fourteen copies, unknown initial count and three candidate age pairs, the difference in agreement is +0.03711345 or −0.00161033 depending on the data-generating root count.

The general ranking of the remaining proposed measures on larger trees remains open. Felsenstein’s own later finite drift evaluation and earlier reconstruction comparisons are credited in the paper. [Manuscript](docs/paper.pdf) · [LaTeX](docs/paper.tex) · [Felsenstein (1985)](https://doi.org/10.1093/sysbio/34.3.300)

Run `python3 checks/verify.py` in this directory. It exhausts the six-copy experiment with rational arithmetic and integer comparisons for radicals, then checks the fourteen-copy reference profile over 45 nuisance settings. [Implementation](checks/distances.py) · [Checks](checks/verify.py)

The standalone branch is `packages/felsenstein1973.3`, with Lean project root `lean`. The 16 compared statements are **uncompiled**, with four direct implementation proof holes. [Source audit](docs/REPORT.md) · [Metadata](lean/palomar/DriftDistance/formalization.yaml)
