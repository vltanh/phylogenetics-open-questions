# A nonunit Forward tail exponent for probabilistic local alignment

This package addresses [eddy2008.2](../../../questions/eddy2008.2.json). Sean R. Eddy posed the conjecture in “Expected Distributions Conjectured for Local Viterbi and Forward Scores,” p. 3. OpenAI Codex derived the results and drafted the formalization. The-Anh Vu-Le directed the research. [Original paper](https://doi.org/10.1371/journal.pcbi.1000069)

A fully normalized two-match profile in Eddy's architecture has logarithmic null tail slope $2\log z$ for base-$z$ Forward scores, with $\log L=o(s_L)$ and $s_L=o(L)$ for natural-log thresholds. Both one-domain and multidomain scoring are covered, as are explicit conditioning on length and padded growing profiles. The counterexample uses biased insert emissions. For ungapped profiles with sufficient match information, a separate theorem gives the conjectured slope. The manuscript specifies the threshold conditions and discusses practical profile calibration.

- [Paper (PDF)](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact check](checks/verify.py). Run `python checks/verify.py` to compare all binary target words of lengths one through seven against an independent generative Forward recursion. The check also verifies the length correction and the rational tilt at exponent two.
- [Lean project](lean/) and [Palomar metadata](lean/palomar/ForwardExponent/formalization.yaml)
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

The Lean development has six draft theorems with unfinished proof bodies. Elaboration, proof checking and Comparator are deferred. The base-$z$ slope follows from rescaling the natural-log thresholds in the theorem statements. The 20-symbol example is a consequence of the binary construction in the manuscript.
