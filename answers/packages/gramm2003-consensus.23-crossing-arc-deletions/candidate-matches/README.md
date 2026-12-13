# Two-sided arc-preserving alignment with few viable matches

**Partial for gramm2003-consensus.23.** Both inputs may have arbitrary crossing arcs. Compute the position pairs that occur in any sufficiently long ordinary common subsequence. If each connected component of this bipartite graph has a side with at most two choices per position, deletion-budget LAPCS is fixed-parameter tractable. For normalized total budget K the running time is O*(2.3146^K). The unrestricted two-crossing classification remains open.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Reference search and formula exporter](checks/solver.py) · [Lean declarations](lean/ArcChoices/Results.lean) · [Palomar package](lean/palomar/ArcChoices/formalization.yaml)

## Scope and sources

Gramm asks about two-sided deletions and arc matchings, with one or both inputs permitting crossings. The earlier manuscript solves the one-nested-input case and covers a small number of exceptions to nestedness. This extension allows arbitrarily many necessary exceptions on both inputs. It applies also when different arcs share endpoints. The graph encoding of conflicts and the fixed-parameter clause-deletion solver are published. The component and packing bounds relating the clause deficit to the sequence deletion budgets are the contribution here. [Gramm, Chapter 8, Question 2, p. 153](https://d-nb.info/973911271/34) · [Earlier manuscript, PR 693](https://github.com/vltanh/phylogenetics-open-questions/tree/b229a1ad48c36976f3e1370397e1c795bb9499bc) · [Blum et al.](https://doi.org/10.1016/j.cor.2020.105089) · [Razgon and O’Sullivan, Theorem 7](https://doi.org/10.1016/j.jcss.2009.04.002) · [Lokshtanov et al., author version, Corollary 2](https://arxiv.org/pdf/1203.0833)

## Reproduction

Run `python3 -B checks/verify.py` from this directory. The implementation computes viable matches via prefix and suffix LCS tables, constructs conflict pairs and component blocks, exports the ordinary clause multiset through `formula`, and finds a witness by exact branch-and-bound through `solve`. The advertised parameterized runtime uses the published Almost 2-SAT algorithm. The reference executable does not implement that subroutine.

The verifier compared 12,738 decision instances with induced-subword enumeration and evaluated all assignments to the emitted CNF in 3,534 eligible instances. The additional three-letter family has many pairwise crossings and unbounded deletion budgets. The three-page PDF built with pdfLaTeX. Palomar metadata, source layout, shared definitions and Challenge/Solution signatures were checked statically. Catalogue validation and indexing ran on the PR.

## Paper to Lean

The word lengths give finite position types. A candidate has two coordinates and an alignment is a list strictly increasing in both. The predicate for viable candidates asks directly for a sufficiently long plain alignment containing the pair. The compatibility relation tests both order and induced arcs. The block partition requires disjoint singleton or conflicting pair blocks covering the viable matches. The count of false clauses adds one per empty block and the repeated negative clauses for each violating pair. The component theorem bounds the block deficit from the two coordinate totals.

The library has six targets. Five have explicit `sorry` proofs and the unary-deficit bound has an uncompiled `omega` proof. In addition there are six intentional Challenge placeholders. The LCS-table implementation, matching and component construction, and the external solver's machine-time bound have paper-level evidence. Lean compilation, kernel audit, Comparator, registry preflight and independent review remain outstanding.

OpenAI Codex developed this extension and its executable checks for the Formal Phylogenetics project. The original question and published component results are credited in the manuscript.
