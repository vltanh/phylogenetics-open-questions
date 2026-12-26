# Hard residue constraints in polymer alignment

A draft partial answer to [hernandezguia2005.5](../../../questions/hernandezguia2005.5.json).
Given fixed residue correspondences, the manuscript characterizes the classes
reachable by singleton polymer moves and proves that moving forced bundles as
units reconnects the feasible space. A dynamic program exactly counts, samples
and optimizes alignments under hard positional constraints.

The input constraints are supplied. The original paper's use of phylogenetic
trees, the inference of reliable constraints, and empirical performance on
the source datasets remain open here.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and prior work audit](docs/SOURCES.md)
- [Credits](docs/CREDITS.md)
- [Lean model](lean/AnchoredPolymer/Model.lean) and [draft results](lean/AnchoredPolymer/Results.lean)
- [Standalone Palomar source archive](submission/hernandezguia2005.5-anchored-polymers-palomar.zip) and [SHA-256](submission/SHA256SUMS)

Run the independent enumeration and archive checks with Python 3, from the
package directory.

    python3 checks/verify.py
    python3 checks/package.py --check

The Lean result file has nine unfinished proofs. The Palomar Solution mirrors
these declarations under the shared model in Challenge. Lean compilation and
Comparator are deferred. The manifest pins the Lean toolchain and the full
Mathlib dependency tree. Bounds on enumeration and graph diameter, and gap-run
scoring, are mathematical results of the manuscript. The Python checks compare
their relevant consequences on small finite cases.
