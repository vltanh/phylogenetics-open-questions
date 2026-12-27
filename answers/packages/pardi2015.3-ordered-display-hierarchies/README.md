# Identifying reticulation order from lagged displayed trees

The two networks in [Pardi and Scornavacca, Figure S10](https://doi.org/10.1371/journal.pcbi.1004135.s001) can assign the same probabilities to the same three weighted displayed trees. With independent stationary binary Markov switches at their two reticulations, one display depends on one switch in the first network and on both switches in the second. Its indicator's lag-zero, lag-one, and lag-two covariances give an exact separating determinant.

The general algorithm recovers a binary decision hierarchy with distinct terminal display labels when every switch has a nonzero eigenvalue of absolute value less than one. It finds the base of smallest absolute value in each cross-lag exponential expansion and reconstructs the hierarchy from the resulting distances. Repeated eigenvalues and product collisions are permitted. It recovers the stationary branch probabilities and transition laws, including signed correlations. Completely fresh switches can erase the hierarchy. The paper also gives an open set where the same figure can be distinguished from ordered site patterns under shared binary symmetric emissions.

    python checks/verify.py
    python checks/package.py

The exact checks cover signed and repeated rates, coincident exponential bases, a recovered hierarchy, the published weighted tie and the emission rank condition. PDF and standalone Palomar source are included. Lean v4.37.0-rc1 and Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 are pinned. The Palomar schema is v0.4 at 99c678e569c7c4c0772db297c5ddd5e4c9b6322e with SHA-256 25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce.

[TeX](docs/paper.tex) · [PDF](docs/paper.pdf) · [Theorem map](docs/theorem-map.tsv) · [Palomar source](submission/palomar-source.zip)

Four draft Lean proofs remain unfinished. The continuity argument for the full-rank binary emissions and the pointwise consistency argument appear in the manuscript. Lean and Comparator execution were deferred.

Fabio Pardi and Céline Scornavacca posed the question and gave the weighted pair. The-Anh Vu-Le directed research for Formal Phylogenetics. OpenAI Codex developed the draft, the exact checks, and the Lean statements.
