# When do rooted triplets have a unique network witness?

Questions `to2009.5` and `habib2012.4` ask when a triplet set has a single consistent network. The manuscript gives the answer under the original degree convention and an exact uniqueness test at every fixed level when each blob has at least three exits. The latter convention is used in `vaniersel2009.10`.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone archive](submission.zip) · [Archive checksum](submission.sha256)

With `algorithm/` on the Python import path, `bounded_level.count_reduced(taxa, k, required, forbidden)` counts networks up to leaf-labelled isomorphism. A triple `(a, b, c)` represents the cherry `a, b` with outgroup `c`. A count of one certifies uniqueness. The positive-input function `count.count(taxa, triplets, mode)` supports three modes: `binary` for level one with triangles, `reduced` for level one with at least three exits per blob, and `tree` for level zero. Both functions use the Python standard library.

In `lean/`, run `lake build` with the pinned toolchain and Mathlib revision. Lean proves the binary degree and generator-side identities, the canonical encoding's exact equivalence with labelled isomorphism, finite counting of bounded legal networks, the size and count consequences of a branching-excess certificate, and the five-taxon recurrence example. Lean also counts the three local choices at each ordinary split. The manuscript proves existence of the exit hierarchy, the graph decomposition and triangle fibre, the padding and uniqueness results, and correctness and complexity of the general recurrences.

Run `sha256sum -c submission.sha256` to check the archive before extraction and `sha256sum -c MANIFEST.sha256` from the extracted package directory. Rebuild the archive with `python3 checks/package.py`.
