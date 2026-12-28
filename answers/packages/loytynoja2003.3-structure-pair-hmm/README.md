# Structure-state phylogenetic pair alignment

[Manuscript PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone source](submission/source.tar.gz) · [Proof scope](docs/CREDITS.md)

Each structural class has its own stationary background and substitution process on the two guide branches. Both match and gap moves carry a class. With a persistence-and-redraw class transition, forward, backward and Viterbi inference take $O(K(m+1)(n+1))$ arithmetic after the emission tables are supplied. Here $K$ is the number of classes and $m,n$ are the child profile lengths.

Lean verifies the match law, the sum-product and max-product contractions, and equality of the forward grid normalizer with the finite sum over explicit paths. The manuscript gives the backward and Viterbi algorithms, traceback and the arithmetic bounds. Run `python3 checks/verify.py` to compare exact likelihoods, maxima and unnormalized visit masses with path enumeration.

MUMMALS supplies published evidence for structural match states on low-identity benchmarks. Empirical fitting and accuracy for the branch-length model remain open.
