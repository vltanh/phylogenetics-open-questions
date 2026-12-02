# Invisible prefixes in nonbinary phylogenetic networks

**Claimed counterexamples** for `vaniersel2014.2` under the original recoverability definition and competitor class. The complete induced trinet table of any rooted star on at least three leaves also comes from infinitely many normalized, block-recoverable networks of exact level two. The star is tree-child, so the same table also refutes encoding a nonbinary tree-child network against all block-recoverable competitors. [Original definitions and question, Sections 2 and 6](https://doi.org/10.1007/s00285-013-0683-5)

The counterexamples put one or more biconnected components above the lowest stable ancestor of all leaves. The draft proves that trinets omit this prefix, that a nonempty invisible prefix must contain a block of rank at least two, and that separated reticulations make the original recoverability condition equivalent to requiring the lowest stable ancestor to be the root. All normalized tree-child networks satisfy the root condition. Encoding within the nonbinary tree-child class or against general root-recoverable nonbinary competitors is a separate question. [Later root convention, “Mathematical Definitions,” p. 105](https://doi.org/10.1093/sysbio/syu076)

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Python certificate](code/check.py), [scope and checks](docs/REPORT.md), and [credits](docs/CREDITS.md)
- [Lean definitions](lean/NonbinaryTrinets/Defs.lean), [Lean targets](lean/NonbinaryTrinets/Results.lean), and [standalone Palomar ZIP](palomar-source.zip) with [checksum](palomar-source.zip.sha256)

Run `python -B code/check.py` from this directory. The checks cover 882 restrictions of 42 explicit graphs and 679 normalized DAGs from exhaustive forward-arc enumeration on at most seven vertices. The pinned Lean draft has seven unfinished proofs. Lean compilation, Comparator and NanoDa are deferred.
