# Exact parameter cells for progressive alignment

On a fixed guide tree, a final labelled alignment determines every intermediate merge. Its parameter set is therefore one convex cell described by strict and weak affine inequalities. With a polynomial-time fixed-parameter merge oracle, fixed parameter dimension, and a bounded rational window, the paper enumerates every cell in time polynomial in the input and the number of final alignments. It includes alignments selected only on lower-dimensional tie faces.

This is a partial answer to [fernandezbaca2004.2](../../../questions/fernandezbaca2004.2.json). The method also handles a parameter-dependent guide formed by affine-score decisions, with polynomial complexity then measured in complete decision transcripts. Nonaffine normalization and arbitrary iterative profile changes fall outside this result.

- [Draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Lean statement map and unfinished proofs](LEAN.md)
- [Standalone Palomar source](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)
- [Exact rational checks](checks/verify.py), including 14 local face cases and 27 progressive alignment cases

David Fernández-Baca, Timo Seppäläinen and Giora Slutzki posed the question. The-Anh Vu-Le directed this research contribution. OpenAI Codex developed the result and prepared the draft, exact checks, and Lean statements. Lean compilation is deferred.
