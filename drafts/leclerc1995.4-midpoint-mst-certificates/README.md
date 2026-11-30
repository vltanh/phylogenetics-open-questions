# leclerc1995.4 — Midpoint certificates for all minimum spanning trees

**Status: Claimed (mathematical answer); Lean source-reviewed, uncompiled.**

Original question: Leclerc (1995), Section 7, p. 234, asks for a simple relation between a tree metric's minimum spanning tree and its X-tree representation. Catalogue status was open. The complete mathematical answer handles all finite positive tree metrics, all ties and arbitrary labels, not only chain MSTs.

- docs/paper.tex: draft manuscript (source, not rendered). Theorem 1 establishes weak and strict cut equivalences; Lemma 2 gives the midpoint identity; Corollary 3 identifies possible and compulsory edges; Lemma 4 gives direction classes.
- docs/contact-factorization.md: full mathematical proof of an independent product decomposition of all MSTs, exact count, weight, algorithms and uniform sampling.
- lean/MidpointMST: numerical proof draft for the seven Palomar challenge statements. Source-level review, no compilation or axiom audit executed. Graph exchange, geometric realization, and the graph/combinatorial algorithmic corollaries are not formalized.
- lean/palomar/MidpointMST: Challenge, Solution, comparator config, draft metadata.
- checks/verify.py: independent exhaustive Prüfer enumeration on generated metrics. A local run of the check algorithm passed 162 metrics and 492696 labelled spanning trees.

Prior work: DOI 10.1007/bf03040856 (original), 10.1007/978-3-642-51175-2_13 (abridgements), 10.1016/S0012-365X(98)00073-9 (2-tree abridgements), 10.7155/jgaa.00447 (Kalaghatgi and Lengauer, selected topologically related MSTs; their results already provide part of the requested relation). The original journal full text was unavailable during this pass. No claim that the standard cut properties are new, or that the factorization is historically novel. No earlier indexed draft/PR or branch for leclerc1995.4 was found at selection; leclerc1995.5 concerns a different optimization question.

Run the check with python3 checks/verify.py. Build the manuscript with pdflatex docs/paper.tex. For Lean, cd lean; lake update; lake build; lake env lean scripts/Audit.lean. Comparator configuration is supplied but has not been executed. Submission and kernel validation remain to be done. Challenge intentionally contains sorry; Solution and library do not. Do not report this package as formally verified until the kernel and comparator pass.
