# leclerc1995.4 — Midpoint certificates for all minimum spanning trees

**Mathematical status is Claimed.** The pinned Lean build and local axiom audit passed.

Original question: Leclerc (1995), Section 7, p. 234, asks for a simple relation between a tree metric's minimum spanning tree and its X-tree representation. The complete mathematical answer handles all finite positive tree metrics, all ties and arbitrary labels, not only chain MSTs.

- [Manuscript source](docs/paper.tex). Theorem 1 establishes weak and strict cut equivalences; Lemma 2 gives the midpoint identity; Corollary 3 identifies possible and compulsory edges; Lemma 4 gives direction classes. The main manuscript now also proves the full contact factorization, uniform sampler, and linear-arithmetic construction, count and weight algorithm.
- [Contact factorization](docs/contact-factorization.md) proves the independent product decomposition of all MSTs, exact count, weight, algorithms and uniform sampling.
- The [Lean library](lean/MidpointMST/) proves the weak and strict cut equivalences, midpoint and direction identities, and the two interior-contact arithmetic identities. The manuscript proves graph exchange, geometric realization, contact factorization and algorithmic complexity.
- The [Palomar package](lean/palomar/MidpointMST/) contains the independent Challenge, Solution, configuration and metadata.
- The [exhaustive check](checks/verify.py) passed for 162 metrics and 492,696 labelled spanning trees.

Prior work: DOI 10.1007/bf03040856 (original), 10.1007/978-3-642-51175-2_13 (abridgements), 10.1016/S0012-365X(98)00073-9 (2-tree abridgements), 10.7155/jgaa.00447 (Kalaghatgi and Lengauer, selected topologically related MSTs; their results already provide part of the requested relation). The original journal full text was unavailable during this pass. No claim that the standard cut properties are new, or that the factorization is historically novel. No earlier indexed draft/PR or branch for leclerc1995.4 was found at selection; leclerc1995.5 concerns a different optimization question.

The [rerooting implementation](checks/linear_contacts.py) passed the [independent rerooting check](checks/verify_reroot.py) for 205 weighted trees with two to six taxa, plus singleton and dead-branch cases. The check compares contacts, witnesses, counts and weights against exhaustive Prüfer enumeration and distance-matrix midpoint certificates.

Run the following commands from this directory.

```sh
python3 checks/verify.py
python3 checks/verify_reroot.py
(cd lean && lake exe cache get && lake build && lake env lean scripts/Audit.lean)
(cd docs && latexmk -pdf paper.tex)
```

All nine Solution targets and all 12 library theorems passed the local axiom audit. The independent Challenge contains the nine intentional target holes. Comparator and NanoDa validation are pending.
