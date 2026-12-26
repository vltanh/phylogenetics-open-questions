# Matching certificates for lower bounds on phylogenetic parsimony

Partial answer to [`warnow2005.3`](../../../questions/warnow2005.3.json).
Tandy Warnow asks for lower bounds that quantify the distance between a heuristic parsimony score and the optimum. [Original chapter, §1.2.3, p. 1-5](https://tandy.cs.illinois.edu/dcm-chapter.pdf#page=5)

A maximum-weight matching gives the exact unordered parsimony score for binary characters whose smaller state class has two taxa. The formula also holds under compatible required splits and a fixed partial topology. A matching dual certifies the bound for independent checking. The draft gives an incumbent-based split deduction, a multistate recoding bound, and the exact gap for fractional combinations of bounded site groups in a simple family. General mixed-character tightness and practical pruning gains remain open.

- [Draft paper PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Original formulation and prior work](docs/SOURCES.md)
- [Draft Lean statements](lean/ParsimonyMatching/Main.lean)
- [Pinned standalone Palomar package](palomar-parsimony-matching.tar.gz) and [metadata](lean/palomar/ParsimonyMatching/formalization.yaml)
- [Exact small-instance checks](checks/verify.py), run with `python3 checks/verify.py`

The Lean draft has nine unfinished proofs. It models binary topologies by their nontrivial split systems and treats the doubleton score formula as a definition. The graph realization of those split systems, the biological site-score interpretation, the weighted matching algorithm, and the polynomial-size strong dual certificate are manuscript arguments. Lean and Comparator compilation were deferred.

The-Anh Vu-Le directed the work. OpenAI Codex (GPT-6.2) assisted with the manuscript, exact checks, and Lean statements.
