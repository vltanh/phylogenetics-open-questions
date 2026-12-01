# Order independence of forbidden rooted-triple saturation

**Claimed** for `ebert2026-triples.1`. Every run of Ebert, Lindeberg and Hellmuth's Definition 5.11 returns the same relation, including when the required and forbidden triples have no common realization. For each forbidden triple, the two outer leaf pairs are tied once its four premise comparisons hold. Transitivity then forces the two reverse comparisons to occur together. The source's exact-pattern test detects a violated implication, and all schedules terminate at the least relation satisfying those implications and the LCA closure rules. Theorem 1 covers arbitrary seeds, including the authors' extra prescribed-LCA diagonals.

- [Manuscript (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Queue algorithm](checks/saturate.py) and [finite cross-check](checks/check.py)
- [Lean definitions](lean/TripleSat/Defs.lean), [draft proofs](lean/TripleSat/Main.lean) and [standalone Palomar source archive](TripleSat-source.tar.gz)

## Original question and prior work

The authors ask about equality of the relations after Remark 3, p. 17 of arXiv v1. Their Definition 5.11 uses all forbidden triples, three distinct leaves and ordinary LCA-display. Lemma 5.12 proves termination, and Theorem 5.15 decides feasibility. Equality of endpoints requires the guard argument above. The published generic iteration theorem assumes monotone inflationary maps. The four-premise reformulation makes that hypothesis applicable here. [Ebert, Lindeberg and Hellmuth, §§3 and 5.2](https://arxiv.org/html/2606.24415v1#S5.SS2) · [Apt, Theorem 7 and Corollary 8](https://ir.cwi.nl/pub/17342/17342A.pdf)

The historical package index and open/closed GitHub PR searches by question ID, author and saturation keyword were checked on December 1, 2026. PR 479 concerns triplet-set saturation in a level-1 encoding theorem. Its saturation condition differs from Definition 5.11. The literature search found no direct earlier answer to Remark 3. [PR 479](https://github.com/vltanh/phylogenetics-open-questions/pull/479)

## Source bridge and checks

| Manuscript or primary source | Lean draft |
| --- | --- |
| Source §2 and §3, unordered pairs $xy$ including the singletons $xx$, support, transitivity, cross-consistency, closure as an intersection | `Sym2 (Fin n)`, `Support`, `Trans`, `Cross`, `Covers`, `cl` |
| Source §5, ordinary rooted triples | `Triple` enforces three distinct taxa. Swapping the first two entries leaves the seed entries unchanged as a set and permutes the premise and head comparisons. An input can use either representative or both. |
| Definitions 5.9 and 5.11, four present comparisons and two absent comparisons; loop and stop test | `premise`, `heads`, `enabled`, `Run`, `Final` |
| Theorem 1, least closed extension of an arbitrary seed | `TripleSat.least_final` |
| Corollary 2, original saturation procedure | `TripleSat.order_independent`; the additional-diagonal case also follows by specializing `least_final` |
| Queue implementation and complexity | Manuscript and Python. The Lean project targets the mathematical endpoint characterization. |

Run `python checks/check.py` from this directory. It checks all 64 three-leaf required/forbidden family pairs, plus 340 seeded four- and five-leaf inputs. It explores every legal run up to identical intermediate states and compares the outputs with synchronous positive closure and the queue algorithm. All 404 inputs passed. Seventy had more than one first move, and twelve admitted runs of different lengths. Tectonic compiled the three-page PDF. Comparator and Lean compilation were deferred. The library has one unfinished proof of closure idempotence (`cl_idem`, source Theorem 3.3). The two deliberate Challenge holes are separate.

OpenAI Codex developed the argument and drafts using the Formal Phylogenetics catalogue. A second Codex agent compared the guard, transitivity argument, invariant and complexity bound to the primary source. Human mathematical review is pending.
