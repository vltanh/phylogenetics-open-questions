# Three states suffice for hardness of the phylogenetic number problem

A draft answer to goldberg1996-phylogenetic-number.2. The unrestricted
ℓ-phylogeny decision problem is NP-complete with at most three states
per character when ℓ is supplied with the input. The reduction allows
novel ancestral vectors and leaves the topology unrestricted.
Binary-only instances and the additional restriction that ℓ is a
fixed constant greater than one remain outside the result.

The [TeX](docs/paper.tex) and [PDF](docs/paper.pdf) give the explicit
binary construction, the marked-fiber separation lemma and a
polynomial reduction from unrestricted perfect phylogeny. The
construction attains ℓ = Θ(N^(1/3)) for N target input vectors.

Run the checker at checks/verify.py. It tests the exact binary
component counts, distant marker paths and forward witness trees.
The [standalone Palomar archive](submission.zip) includes pinned
Lean dependencies, the manuscript, Challenge, Solution, Comparator
and checks. Four library proofs are unfinished. Lean and Comparator
were deferred. See [proof inventory](docs/REPORT.md) and
[credits](docs/CREDITS.md).
