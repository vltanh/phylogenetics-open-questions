# Maximum-likelihood refinement at guide degree four

Partial answer to `bonet1998.3`, posed in Bonet, Steel, Warnow and Yooseph, §5 of the journal article, p. 405. See the [draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex).

The input can restrict every unresolved vertex to degree four along one path. With freely fitted common-mechanism Jukes–Cantor lengths, the draft establishes hardness for explicitly given alignments containing missing data and for fully observed alignments with binary-encoded pattern counts. An explicit fully observed alignment is also hard when a common positive rational transition probability is supplied. The unrestricted fitted-length case with an explicit fully observed alignment remains open here.

The proof identifies the dependence on the repository’s exact degree-four parsimony construction. It adapts Tuffley and Steel’s constant-column reduction and Roch’s approximation argument, with topological constraints held fixed. The sparse gadget removes the common parsimony cost of inactive vertices and permits a constant relative gap with an explicit padded alignment.

Run `python checks/verify.py` to reproduce the reported finite checks. It compares literal sparse trees with the Independent Set objective, compares exact rational pruning with enumeration, and checks the likelihood bounds on representative parameter vectors.

The [Lean library](lean/LikelihoodRefinement/Verified.lean) proves the transition and pruning identities, uniform short-edge likelihood bounds and strict ordering for trees with the same edge count. A constant site bounds the likelihood in terms of any chosen edge. For the sparse spine construction, the binary pruning recursion gives the score identity, independent-set extraction and realization directly.

The separate [draft module](lean/LikelihoodRefinement/Statements.lean) states the uniform padding bounds and order comparison for encoded pattern counts. Their proofs and the complexity reductions are in the manuscript. The verified library and Solution have no dependency on that module.

Run `lake build LikelihoodRefinement Palomar` and `lake env lean scripts/Audit.lean` from `lean/`. The [standalone archive](palomar-source.zip) contains the pinned project and [Comparator configuration](lean/palomar/LikelihoodRefinement/comparator.json).

See [credits](docs/CREDITS.md) for attribution.
