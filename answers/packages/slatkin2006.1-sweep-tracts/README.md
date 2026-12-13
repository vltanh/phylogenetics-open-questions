# The length of a concordant tract around an ancestral sweep

Catalogue question [slatkin2006.1](../../../questions/slatkin2006.1.json) asks for a formal analysis of the spatial concordance effect of an internal-branch selective sweep. The draft gives separate formulas for concordance probability, captured width, and the contiguous tract that includes neutral extensions. [Slatkin and Pollack, Figure 1 and Discussion, p. 1984](https://doi.org/10.1534/genetics.105.049593)

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact verification and formula calculator](checks/verify.py). Run `python checks/verify.py`. No external dependency is required.
- [Draft Lean](lean/SweepTracts/Main.lean) and [standalone Palomar source](submission/palomar-submission.tar.gz) with [checksum](submission/SHA256SUMS). Seven Lean proofs remain unfinished. Lean and Comparator are deferred.

The answer is partial. The closed conditional tract law uses an independent hard-sweep capture model and a two-state Markov neutral approximation. The companion literature record covers published quantitative simulations. [Dutheil et al.](https://doi.org/10.1371/journal.pgen.1005451)
