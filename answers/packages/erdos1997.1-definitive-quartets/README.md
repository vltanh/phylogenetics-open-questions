# Definitive quartet sets and reconstruction without the parent tree

This package proposes a resolution of `erdos1997.1`. The exact structural condition is published. A set defines its binary parent precisely when it distinguishes each internal edge and its partition intersection graph has a unique minimal restricted chordal completion.

For reconstruction given just the quartet set, the draft derives a conditional boundary from the published parsimonious quartet reduction and Valiant–Vazirani isolation. A randomized polynomial-time algorithm that recovers the parent on every definitive input exists exactly if NP equals RP. This concerns reconstruction under a uniqueness promise, where there is no candidate tree in the input.

The reference algorithm classifies a quartet input as incompatible, definitive, or ambiguous. It reconstructs the binary parent of a definitive input using $O(n\log n)$ compatibility tests, each on the unchanged input plus one quartet containing a fixed anchor taxon. On every promise family of definitive inputs, polynomial-time reconstruction is equivalent to polynomial-time feasibility testing of such tagged single-quartet extensions. Bounded display graph treewidth gives one fixed-parameter tractable instance of the procedure.

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exact reference and checks](checks/verify.py)
- [Lean draft](lean/DefinitiveQuartets/Main.lean), [definitions](lean/DefinitiveQuartets/Defs.lean), and [standalone Palomar source](submission.zip)
- [Source and prior-work log](RESEARCH.md)

Run `python3 answers/packages/erdos1997.1-definitive-quartets/checks/verify.py` from the repository root. Its compatibility oracle enumerates displaying trees for the small test instances. The check covers all 32,768 five-taxon quartet subsets and 600 seeded inputs on six and seven taxa, including both compatible and incompatible inputs.

Lean compilation and Comparator were deferred. Main and Solution contain six explicit proof holes. The Lean statements give the feasibility and reconstruction interfaces, finite isolation bound, and adaptive classification and query count. The geometry, published bijections and graph and complexity applications are stated with their hypotheses in the paper.

Péter L. Erdős, Michael A. Steel, László A. Székely, and Tandy J. Warnow posed the question. The-Anh Vu-Le directed the investigation. OpenAI Codex drafted the mathematics, implementation, paper, and Lean source.
