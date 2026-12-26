# Reconstructing weighted level-1 network displays from joint distance moments

[Pardi and Scornavacca, p. 4](https://doi.org/10.1371/journal.pcbi.1004135) proposed developing distance-based and Bayesian fits that use network edge lengths. This draft studies one distance model with one co-observed displayed-tree distance matrix per locus. Cycles are vertex-disjoint and have at least four attachment groups. Edge lengths are positive and inheritance switches at different cycles are independent with probabilities in \((0,1)\).

A scan of quartet contrasts uses moments through order four to recover all display probabilities and lengths in compact form. This works at a 50:50 switch. Combining the scan with Xu and Ané's mean-distance theorem identifies the binary semidirected graph, the inheritance probabilities assigned to its incoming hybrid edges, and its positive lengths up to one explicit transfer per hybrid. With independent centered Gaussian measurement noise of known covariance, correcting the moments gives the same population identifiability and a pointwise consistent threshold estimator.

The data model requires joint observations across leaf pairs measured on the same display. An average distance matrix alone loses an additional edge-length parameter at each hybrid. Root placement, shorter cycles, lineage-specific rate variation and incomplete lineage sorting fall outside the draft's conclusions.

## Checks and artifacts

    python checks/verify.py
    python checks/package.py

The exact rational verification uses two connected cycles, including a balanced switch, an independent error with Gaussian moments through order four, and the rank of the length constraints. The pinned toolchain is Lean v4.37.0-rc1. Mathlib is pinned to 31ce06eaadf4a200c0e1407c5f10953cf606b8f8. Palomar metadata follows schema v0.4 at 99c678e569c7c4c0772db297c5ddd5e4c9b6322e with SHA-256 25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce.

[TeX](docs/paper.tex) · [PDF](docs/paper.pdf) · [Theorem map](docs/theorem-map.tsv) · [Palomar source](submission/palomar-source.zip)

The three draft Lean proofs remain unfinished. The Lean fiber result begins with the undirected graph identification, which the manuscript imports from Xu and Ané. Gaussian measurement error and statistical consistency are covered in the manuscript. Lean and Comparator execution were deferred.

## Attribution

Fabio Pardi and Céline Scornavacca posed the research direction. Jingcheng Xu and Cécile Ané proved the mean-distance theorem used in the proof. The-Anh Vu-Le directed this investigation for Formal Phylogenetics. OpenAI Codex developed the new arguments and prepared the TeX, example checks and draft Lean statements.
