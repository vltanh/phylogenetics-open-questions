# Event and block-size parameters for tandem duplication parsimony

This package answers `gramm2003-consensus.36` for Tang, Waterman and Yooseph’s model of tandem duplication from one ancestral copy. Each chronological event copies a contiguous block and places the daughter blocks side by side.

- With site-additive costs, including Hamming, an event budget \(k\) yields an exact \(2^{O(k^2)}\) factor times a polynomial in input size. The search uses the physical order of extant copies and scores each gene genealogy by fixed-tree parsimony.
- Maximum block size alone is para-NP-hard. The draft verifies the binary Hamming case \(B=1\) using explicit split constraints in Jaitly et al.’s reduction.
- A fixed polynomial-time metric on whole words makes the problem NP-hard with only three copies and two events. The example shows what can happen when the scoring assumption is only the triangle inequality.

[Manuscript PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source audit](docs/sources.md) · [Standalone Palomar archive](palomar-source.zip)

Run `python checks/verify.py` to replay the exact tests in [results.json](checks/results.json). These compare forward and reverse history enumeration and independent exhaustive site labelings. The checks also cover the binary gadget table, four Max-Cut instances, and the two cases of the metric example.

The pinned draft Lean project states nine propositions covering the combinatorial and scoring claims. [Challenge](lean/palomar/TandemEventFPT/Challenge.lean) and [Solution](lean/palomar/TandemEventFPT/Solution.lean) share the mathematical definitions. All nine proofs contain `sorry`. Lean and Comparator compilation are deferred. The draft site recurrence scans an edge list. The manuscript’s per-history time bound uses child adjacency lists. The tagged-word draft states the reduction identity for a decoded formula, and the manuscript establishes the polynomial encoding and evaluation.

Jens Gramm posed the question. Tang, Waterman and Yooseph formulated the duplication model. Jaitly and colleagues supplied the original hardness reduction. The-Anh Vu-Le directed this research. OpenAI Codex assisted with the proof, checks and Lean draft. A separate Codex agent independently reviewed the mathematical proof.
