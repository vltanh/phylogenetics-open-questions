# Nonunit Gumbel slopes for probabilistic local Viterbi scores

Sean R. Eddy posed [eddy2008.1](../../../questions/eddy2008.1.json) in “Expected Distributions Conjectured for Local Viterbi and Forward Scores,” p. 3. The-Anh Vu-Le directed the research. [Original paper](https://doi.org/10.1371/journal.pcbi.1000069)

Fully normalized local profiles with biased geometric insert emissions give genuinely nonlattice Viterbi scores whose centered distributions converge to Gumbel laws with any prescribed slope $\alpha\log z$, $\alpha>1$. The result covers Eddy's uniform fragments and both hit modes, with growing or fixed queries. A homogeneous growing construction has positive information in every match column and uses only background insert emissions. A separate theorem gives the conjectured slope for long homogeneous ungapped profiles with nonlattice log-odds.

- [Paper (PDF)](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact check](checks/verify.py). Run `python3 checks/verify.py` to compare the interval formula with an independent state-based Viterbi recurrence on small ternary words, both hit modes and representative query profiles at $\alpha=2$. The checker also verifies all-match dominance with background-only insertions.
- [Lean proofs](lean/ViterbiGumbel/Main.lean), [Comparator](lean/palomar/ViterbiGumbel/comparator.json) and [Palomar metadata](lean/palomar/ViterbiGumbel/formalization.yaml)
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

From `lean/`, run `lake build` and `lake env lean scripts/Audit.lean`. Lean verifies the reduction to one domain, the bounded-interval shift inequality, the nonlattice law and its moments, the penalty for background insertions and the ungapped log-odds moment. The manuscript derives the maximal segment and profile limits from the published excursion height estimate.
