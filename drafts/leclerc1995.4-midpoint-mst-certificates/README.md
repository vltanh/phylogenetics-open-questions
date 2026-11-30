# leclerc1995.4 — Midpoint certificates for all minimum spanning trees

**Status: Claimed (mathematical answer); Lean source-reviewed, uncompiled.**

Original question: Leclerc (1995), Section 7, p. 234, asks for a simple relation between a tree metric's minimum spanning tree and its X-tree representation. Catalogue status was open. The complete mathematical answer handles all finite positive tree metrics, all ties and arbitrary labels, not only chain MSTs.

- docs/paper.tex: draft manuscript (source, not rendered). Theorem 1 establishes weak and strict cut equivalences; Lemma 2 gives the midpoint identity; Corollary 3 identifies possible and compulsory edges; Lemma 4 gives direction classes. The main manuscript now also proves the full contact factorization, uniform sampler, and linear-arithmetic construction, count and weight algorithm.
- docs/contact-factorization.md: full mathematical proof of an independent product decomposition of all MSTs, exact count, weight, algorithms and uniform sampling.
- lean/MidpointMST: numerical proof draft for the nine Palomar challenge statements. Source-level review, no compilation or axiom audit executed. The two interior-contact arithmetic identities are included; graph exchange, geometric realization, the graph factorization, and the complexity proof remain paper-level.
- lean/palomar/MidpointMST: Challenge, Solution, comparator config, draft metadata.
- checks/verify.py: independent exhaustive Prüfer enumeration on generated metrics. A local run of the check algorithm passed 162 metrics and 492696 labelled spanning trees.

Prior work: DOI 10.1007/bf03040856 (original), 10.1007/978-3-642-51175-2_13 (abridgements), 10.1016/S0012-365X(98)00073-9 (2-tree abridgements), 10.7155/jgaa.00447 (Kalaghatgi and Lengauer, selected topologically related MSTs; their results already provide part of the requested relation). The original journal full text was unavailable during this pass. No claim that the standard cut properties are new, or that the factorization is historically novel. No earlier indexed draft/PR or branch for leclerc1995.4 was found at selection; leclerc1995.5 concerns a different optimization question.

The independent rerooting implementation and check are in checks/linear_contacts.py and checks/verify_reroot.py: 205 weighted trees (2–6 taxa), plus singleton and dead-branch cases, passed against exhaustive Pruefer enumeration and matrix midpoint certificates. The original test suite remains intact. Run python3 checks/verify.py and python3 checks/verify_reroot.py. Build the manuscript with pdflatex docs/paper.tex. For Lean, cd lean; lake update; lake build; lake env lean scripts/Audit.lean. Comparator configuration is supplied but has not been executed. Submission and kernel validation remain to be done. Challenge intentionally contains sorry; Solution and library do not. Do not report this package as formally verified until the kernel and comparator pass.
