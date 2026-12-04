# Exact isomorphism and symmetry counts by network level

The algorithm aligns a binary semi-directed network's labelled bridge
tree and compares the marked blobs. Its exponential dependence is on
the cycle ranks of the individual blobs. With ranked integer labels it
runs in linear time for every fixed level. It handles parallel arcs and
the exceptional root loop, and can return an exact count of
label-preserving vertex automorphisms. The implementation uses ordinary
sorting for arbitrary leaf strings.

[PDF manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex).

## Reproduction

    python3 blob_iso.py examples/four-blobs.json
    python3 checks/verify.py

With one argument the program counts automorphisms. With two it compares
the networks and counts their isomorphisms. An input contains a dictionary
from leaf labels to vertices and edges in the form [vertex, vertex, directed].
Put the tail first on directed edges. Repeat an entry to represent parallel
occurrences. The output is an exact decimal string and gives the
nontrivial factors from the individual blobs. Checks use a separate
whole-graph permutation comparison on small inputs and exercise
large collections of small blobs and long compressed paths.

## Lean and Palomar

The pinned Lean draft states the bridge-count product, compressed
core size, signed reversal, and local search bounds.
The graph decomposition and search are proved in the manuscript.
Six theorem bodies are unfinished. Lean and Comparator compilation
were deferred.

The [standalone Palomar source](submission/palomar-submission.tar.gz)
contains Challenge, Solution, Comparator metadata, manuscript,
executable, and checks. [SHA-256 checksum](submission/SHA256SUMS).

The-Anh Vu-Le directed the work with OpenAI Codex assistance. The
question is due to van Iersel, Janssen, Jones, Murakami and Reichling.
