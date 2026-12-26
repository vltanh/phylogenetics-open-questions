# Maximum-likelihood refinement at guide degree four

Partial answer to `bonet1998-likelihood-refinement.1`, posed in Bonet, Steel, Warnow and Yooseph, RECOMB 1998 §5 p. 48. See the [draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex).

The input can restrict every unresolved vertex to degree four along one path. With freely fitted common-mechanism Jukes–Cantor lengths, the draft establishes hardness for explicitly given alignments containing missing data and for fully observed alignments with binary-encoded pattern counts. An explicit fully observed alignment is also hard when a common positive rational transition probability is supplied. The unrestricted fitted-length case with an explicit fully observed alignment remains open here.

The proof identifies the dependence on the repository’s exact degree-four parsimony construction. It adapts Tuffley and Steel’s constant-column reduction and Roch’s approximation argument, with topological constraints held fixed. The sparse gadget removes the common parsimony cost of inactive vertices and permits a constant relative gap with an explicit padded alignment.

Run `python checks/verify.py` to reproduce the reported finite checks. It compares literal sparse trees with the Independent Set objective, compares exact rational pruning with enumeration, and checks the likelihood bounds on representative parameter vectors.

The archive `palomar-source.zip` contains a standalone source project pinned to `leanprover/lean4:v4.37.0-rc1` and Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Eight theorem bodies are unfinished. The manuscript gives the computational-complexity transfers. Lean and Comparator compilation were deferred.

The question is credited to the original four authors. The-Anh Vu-Le directed the research. OpenAI Codex assisted with mathematical drafting, finite verification, and the Lean and Palomar sources.
