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

The Lean files state the clock gap using the killed finite-state process and
state key steps for robustness, likelihood and the rescaling symmetries. The
finite-sample probability argument, the average-linkage algorithm and assembly
of the likelihood over arbitrary contact histories remain in the manuscript.
The Challenge has six placeholders. The Solution and main draft each have
three. Lean and Comparator compilation are deferred. The Lean version,
Mathlib commit and transitive dependencies are pinned in this directory.

The standard-library check exercises the cap-two process at several rates,
compares strict clock gaps under the three similarities, and checks the
time-rate rescaling on the same process.

    python3 checks/check.py

The original question and model are by Marc E. Canby, Steven N. Evans, Donald
Ringe, and Tandy Warnow. OpenAI Codex developed the proofs, manuscript, check
and Lean draft under vltanh’s research direction.
