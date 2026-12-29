# Fixed-parameter quartet repair for unrooted supertree profiles

[Bryant and Lagergren, Section 5, p. 301](https://doi.org/10.1016/j.tcs.2005.10.033) ask for efficient algorithms that almost display a profile of unrooted phylogenetic trees. This draft counts each missed resolved quartet separately for every source reporting it. It also treats contractions of source internal edges. A supertree can refine each retained constraint, as in the original paper.

The draft proves fixed-parameter tractability of quartet repair with parameters the original display graph’s treewidth and the error budget. It also proves fixed-parameter tractability in the source count and budget. Each missing source split has a distinct violated quartet whose central path in the source is exactly that edge. The resulting width bound uses Bryant and Lagergren’s Theorem 1 on the contracted profile. A family of virtual restrictions expresses precisely the unmarked observations. Its compatibility can be tested using MSO on the original display graph.

The complete-quartet bound of [Gramm and Niedermeier, Theorem 3](https://doi.org/10.1016/S0022-0000(03)00077-1) already answers the dense single-report case. [Fernández-Baca and Vakati](https://doi.org/10.1016/j.dam.2017.05.002) study input contraction and tree deletion. The companion contraction algorithm is included to explain how the two objectives use the same width bound. Other error conventions remain outside the theorem.

- [Manuscript source](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Theorem map](docs/theorem-map.tsv)
- [Reference checker](checks/verify.py), run with `python checks/verify.py`
- [Standalone Palomar archive](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256), verified by `python checks/package.py`

The reference program checks small instances exhaustively. The general treewidth and MSO algorithm is proved in the manuscript. Six draft Lean declarations cover the key reduction statements. Their proof bodies are unfinished. The decomposition and MSO decision theorems remain manuscript results. Lean and Comparator were deferred.

The package pins Lean `v4.37.0-rc1` and Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The Palomar v0.4 schema is pinned to revision `99c678e569c7c4c0772db297c5ddd5e4c9b6322e`, SHA-256 `25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce`.

David Bryant and Jens Lagergren posed the source question and developed the treewidth method for strict compatibility. The-Anh Vu-Le directed the research for Formal Phylogenetics. OpenAI Codex developed the draft results, wrote the reference checks and prepared the Lean statements.
