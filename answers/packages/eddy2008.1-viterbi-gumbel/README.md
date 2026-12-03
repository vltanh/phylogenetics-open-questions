# Nonunit Gumbel slopes for probabilistic local Viterbi scores

This package addresses [eddy2008.1](../../../questions/eddy2008.1.json). Sean R. Eddy posed the conjecture in “Expected Distributions Conjectured for Local Viterbi and Forward Scores,” p. 3. OpenAI Codex derived the local profile constructions and drafted the formalization. The-Anh Vu-Le directed the research. [Original paper](https://doi.org/10.1371/journal.pcbi.1000069)

Fully normalized local profiles with biased geometric insert emissions give genuinely nonlattice Viterbi scores whose centered distributions converge to Gumbel laws with any prescribed slope $\alpha\log z$, $\alpha>1$. The result covers Eddy's uniform fragments and both hit modes, with growing or fixed queries. A homogeneous growing construction has positive information in every match column and uses only background insert emissions. A separate theorem gives the conjectured slope for long homogeneous ungapped profiles with nonlattice log-odds.

- [Paper (PDF)](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact check](checks/verify.py). Run `python checks/verify.py` to compare the interval formula with an independent state-based Viterbi recurrence over all ternary words of lengths one through five, both hit modes, and three query profiles at $\alpha=2$. The checker also verifies the all-match dominance for background-only insertions.
- [Lean project](lean/) and [Palomar metadata](lean/palomar/ViterbiGumbel/formalization.yaml)
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Six draft Lean theorems have unfinished proofs. Lean elaboration, kernel checking, and Comparator are deferred. The manuscript cites the excursion tail theorem and derives the maximal segment limit. The Lean draft states the finite-alphabet version of that limit and the exact CDF conclusions for the local models.
