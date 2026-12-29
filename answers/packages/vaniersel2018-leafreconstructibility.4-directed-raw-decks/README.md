# Leaf indegrees and reconstruction of directed phylogenetic networks

For at least four taxa, fix the number of parents of each leaf in a rooted simple phylogenetic network. **Every network of that profile is determined by its raw leaf deck exactly when every leaf has one parent.**

A raw card deletes one taxon and its incident arcs, then suppresses vertices of indegree and outdegree one. It retains unlabelled sinks, unary roots and parallel arcs. The [paper](docs/paper.pdf) answers `vaniersel2018-leafreconstructibility.4` for this operation. The [sources](docs/SOURCES.md) explain the scope of the directed question and the separate convention for induced subnets.

* With one parent per leaf, at most three suitably chosen cards determine the diagram, even with several sources and arbitrary internal arc multiplicities. The decoder scans for an exposed sink and otherwise finds a sibling pair by comparing parent identities within a fixed sample of cards. It uses no graph isomorphism oracle.
* For any profile with a multiple-parent leaf, the construction gives nonisomorphic rooted simple networks with identical raw restrictions to every proper subset, for every taxon count at least three. Even a single two-parent leaf suffices. If multiple taxa have more than one parent, the examples can be shortcut-free.

The [research summary](RESEARCH.md) describes the proof ideas. The [formalization guide](docs/FORMALIZATION.md) relates the [manuscript](docs/paper.tex) to the [Lean proofs](lean/RawDeck) and [Comparator targets](lean/palomar/RawDeck/comparator.json). Follow the [local verification instructions](SUBMISSION.md) to check the package, or run `python3 -B checks/verify.py` for the finite graph tests.
