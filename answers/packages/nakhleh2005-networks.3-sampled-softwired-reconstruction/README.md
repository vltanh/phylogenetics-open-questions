# Recovering a normal phylogenetic network from sampled display information

This draft advances `nakhleh2005-networks.3`, Nakhleh and Wang's request for accurate reconstruction from clusters and trees. Their §3.3 defines clusters through displayed trees. The reconstruction error here is the probability of returning a different labelled topology from independent switching-derived records.

- Full displayed trees recover a binary normal network in polynomial time. Each three- or four-leaf restriction needs at most one blob's switch state. At level at most \(k\), \(O(\eta^{-k}\log(n/\delta))\) observations suffice when the two choices at each reticulation each have probability at least \(\eta\) and are independent within a blob. Correlation between blobs within a record is allowed.
- Pooled softwired clusters suffice for binary normal networks without near reticulations, including all binary normal level-one networks. With conditional cluster retention probability at least \(\alpha\), replace the observation-rate parameter \(\eta^k\) by \(\alpha\eta^k\). The manuscript also gives an exact cluster-set realization test for level one and a per-record outlier bound.
- A family of binary normal level-one networks requires \(\Omega(\eta^{-1}\log(n/\delta))\) full-tree records in the worst case. This lower bound applies to every observation derived from the sampled trees.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean theorem map](docs/theorem-map.tsv) · [Standalone Palomar source](submission/palomar-source.zip)

## Source and scope

Nakhleh and Wang's §7, p. 98 poses the broader question. Our input uses their §3.3 switching and induced-cluster operation in the modern normal class. The result leaves broader network classes and statistical recovery under other gene-tree or tree-estimation models open. [Original source](https://doi.org/10.1007/11567752_6)

Bordewich, Linz and Semple's Theorem 3.4 decides whether a listed full display set is realized by a binary normal network and returns the unique realizing network if it exists. Linz and Semple's Theorem 2 uses the complete sets of displayed triples and quads. Francis and Semple's Theorem 1.3 and §§5–6 give complete triple reconstruction within the no-near-reticulation subclass. A rooted triple \(ab\mid c\) is displayed exactly when a softwired cluster contains \(a,b\) and omits \(c\). [Exact display-set algorithm](https://doi.org/10.1016/j.jcss.2026.103811) · [Triples and quads](https://doi.org/10.1007/s00285-020-01533-7) · [Only triples](https://doi.org/10.1007/s00285-026-02483-2)

Kelk and Scornavacca's Theorem 3.2 gives bounded-level construction for input clusters under a containment objective. Their Proposition 3 gives earlier local cluster counting through blob decomposition. Gambette and Huber's Theorem 1 characterizes which level-one networks are determined by their full cluster or display sets within the broader level-one class. Their four-vertex-blob ambiguity and Linz and Semple's Figure 3 show the importance of choosing the competitor class. [Cluster containment](https://doi.org/10.1007/s00453-012-9708-5) · [Level-one encodings](https://doi.org/10.1007/s00285-011-0456-y) · [Tree-child display ambiguity](https://doi.org/10.1007/s00285-020-01533-7)

The all-state PR search found no PR citing this exact ID. Relevant catalogue records cover exact display-set reconstruction (`literature--zhang2019-clusters.3`), regular network reconstruction (`literature--huber2012.10--willson`), complete small-tree encoding (`literature--huber2012.10--linz-semple`), and level-one cluster counts (`literature--nakhleh2005-networks.1--level-one-clusters`). Earlier Pardi packages address weighted or ordered displayed information.

## Checks and draft formalization

The Python 3 checker exhaustively enumerates switchings in six networks, including a level-two blob, nested level-one blobs, and a tree. It verifies local witnessing and pooled projection, computes finite Bayes optima for the lower bound, and tests the per-record replacement threshold.

    python checks/verify.py
    python checks/package.py

Lean is pinned to `leanprover/lean4:v4.37.0-rc1` and Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The Palomar v0.4 metadata follows schema revision `99c678e569c7c4c0772db297c5ddd5e4c9b6322e` with schema SHA-256 `25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce`. The standalone source archive includes the pinned Lean project and manifest, TeX, PDF and executable checks.

The Solution has seven unfinished proofs. The statements cover the graph locality and triple projection, the finite statistical bounds and the independent lower-bound observation model. The literature reconstruction algorithms, their running times, and the graph graft used in the lower bound are documented in the manuscript. Lean and Comparator execution were deferred.

The-Anh Vu-Le directed the work. OpenAI Codex developed the draft mathematics, checks and Lean statements. The original question is due to Luay Nakhleh and Li-San Wang.
