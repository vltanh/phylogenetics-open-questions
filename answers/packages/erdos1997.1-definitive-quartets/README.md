# Definitive quartet sets and reconstruction without the parent tree

A quartet set defines its binary parent precisely when it distinguishes every internal edge and has a unique inclusion-minimal restricted chordal completion of its partition intersection graph. [Grünewald, Humphries and Semple, Theorem 3.2](https://doi.org/10.37236/827).

A randomized polynomial-time decoder for every definitive input exists exactly if NP equals RP. On a specified promise family, reconstruction is polynomial precisely when a tagged feasibility algorithm can test single-quartet extensions that contain a fixed anchor. Bounded display graph treewidth gives a fixed-parameter case of the adaptive procedure.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact reference and checks](checks/verify.py)
- [Lean proofs](lean/DefinitiveQuartets/Main.lean) and [Palomar metadata](lean/palomar/DefinitiveQuartets/formalization.yaml)
- [Standalone source archive](submission.zip) and [SHA-256](submission.zip.sha256)
- [Sources](RESEARCH.md)

From this directory, run `python3 -B checks/verify.py`. The reference uses an exhaustive compatibility oracle on small finite instances. It also checks reconstruction with a split-based oracle on larger synthetic trees.

Lean proves adaptive classification, the tagged oracle equivalence, the centroid-halving query count, preservation of zero and one solutions, and the finite verified-isolation inequality. The manuscript supplies the quartet geometry, structural theorem, published reductions, and display graph and complexity-class applications.

Build from `lean/` in the package or from the root of the extracted archive. Run `lake build` and `lake env lean scripts/Audit.lean`. The Comparator configuration is `palomar/DefinitiveQuartets/comparator.json`.

Péter L. Erdős, Michael A. Steel, László A. Székely and Tandy J. Warnow posed the question. The-Anh Vu-Le directed the investigation.
