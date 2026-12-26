# A bounded search tree for contact-map overlap with sparse candidate windows

For two ordered contact graphs and a required overlap of $M$, let $a$ and $b$ be the numbers of source and target contacts beyond $M$, with $k=a+b$. After isolated vertices are removed, each scored source contact has at most $(2k+1)^2$ possible partners in its position window. Let $t$ count the source contacts with more than two candidates. The [manuscript](docs/paper.pdf) gives a bounded search tree in $k+t$ by branching on those contacts and reducing the remaining choices to Vertex Cover above its linear programming optimum. If each source contact has at most two candidates, the deficit $k$ suffices. This restriction permits both crossing and nested contacts. [Gramm’s question](../../../questions/gramm2003-consensus.25.json)

The [finite replay](checks/verify.py) checks the reduction against complete ordered-injection enumeration, using exhaustive Vertex Cover on the small instances. The [independent replay](checks/independent.py) uses endpoint-restricted alignments, checks exact preservation under isolate removal, and exercises both sharp endpoints of the asymmetric window. The parameterized bound invokes the published Vertex Cover branching algorithm. [Lokshtanov et al., Theorem 2](https://arxiv.org/abs/1203.0833)

Lean proves the window equivalence and cardinality bound, the two-slot integral and fractional cover reductions, and the sparse mixed-pattern example. The [formalization report](docs/FORMALIZATION.md) gives the theorem correspondence and replay commands.

[TeX source](docs/paper.tex) · [Source comparison](RESEARCH.md) · [Standalone source archive](submission/palomar-source.tar.gz) · [Checksum](submission/palomar-source.tar.gz.sha256)

Jens Gramm posed the question. The-Anh Vu-Le directed the work.
