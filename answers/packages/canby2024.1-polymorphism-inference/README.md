# Tree and parameter inference for set-valued lexical characters

[Draft manuscript PDF](docs/paper.pdf) · [TeX source](docs/paper.tex) ·
[Lean draft](lean/Polymorphism/Main.lean) ·
[Standalone Palomar metadata](lean/palomar/Polymorphism/formalization.yaml)

Canby, Evans, Ringe, and Warnow ask whether direct inference under their
set-valued model is feasible beyond maximum parsimony, especially joint
likelihood inference for the tree and numerical parameters. Their Section 7
poses the question on p. 212 (author-copy PDF p. 22). A correction revised
the binary-encoding experiments and retains the generative model.
[Original article](https://doi.org/10.1111/1467-968X.12289) ·
[Correction](https://doi.org/10.1111/1467-968x.70018)

Under the lexical clock without borrowing or homoplasy, exact-match and
Jaccard UPGMA, which the authors evaluated, consistently recover the rooted
genetic tree. The same theorem applies to the probability that independent
uniform draws from the sets agree. It gives a finite-character bound and
allows departures from the clean model when a coupling bounds the disturbance
below half the similarity gap.

Finite truncation of the continuous-time process yields certified likelihood
computation for specified contact and homoplasy kernels and additive-accuracy
joint maximum-likelihood fitting on effective compact domains. Time/rate and
contact/susceptibility symmetries identify numerical parameters that require
normalization. General statistical identifiability after normalization and
scaling the likelihood calculation to realistic datasets remain open.

Lean proves the deterministic comparison of close pairs, the Poisson tail
bound for uniformization, the finite mesh bound and the rescaling identities.
The proof of `clock_similarity_gap` is unfinished. The manuscript derives
the clock gap by conditioning on the shared history and bounds the error of
killing a segment at its birth budget. It supplies the finite sample argument,
the average linkage analysis and the assembly of contact likelihoods.

Run `python3 checks/check.py` to test the cap-two similarity gaps and time
rescaling. Run `lake build Polymorphism Palomar` from `lean/` to build the
library and the registered statements.
