# Direct optimization can score above fixed-alignment parsimony

This package resolves `wheeler1996.4` for Wheeler’s 1996 equal-cost down-pass. It gives three distinct 15-letter DNA strings for which every root and every locally optimal traceback has cost 16. The unique exact sum-of-pairs alignment has fixed-alignment parsimony cost 15 with the same unit costs. A fourth distinct string gives a larger topology search with the same reversal, 17 versus 16 across all fifteen rooted quartet trees.

For the global optimization problem, the package proves that exact tree alignment equals the minimum of static parsimony over all leaf alignments with the same column-additive costs. The gap is an explicit state in the static calculation.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source comparison](docs/sources.md) and [credits](docs/CREDITS.md)
- [Exact checker](checks/verify.py)
- [Lean draft](lean/ExactAlignment/Core.lean) and [pinned standalone Palomar archive](palomar-source.zip)

Run `python checks/verify.py` with Python 3.10 or newer. The checker visits every leaf-prefix state, tests all three cherry choices and fifteen rooted quartets, and checks column parsimony independently by enumerating allowed ancestral states.

Six Lean proofs remain unfinished. Lean and Comparator were deferred. The counterexamples concern the published down-pass and retain all locally optimal traces. Later iterative reoptimization and reproduction of particular historical executable builds are outside their scope.
