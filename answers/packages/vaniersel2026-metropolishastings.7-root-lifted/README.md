# Projected tail transfers in semi-directed network tiers

In the Linz–Wicke convention, every fixed-reticulation tier is connected
under a move obtained by taking a rooted tail transfer between some
partners and projecting its endpoints. The tier diameter is
$\Theta(n+r)$ for $n$ leaves and $r$ reticulations. The proof covers
parallel arcs and the exceptional root loop, as allowed by that
convention. Connectivity using CET alone at arbitrary levels and
the more restrictive normalized network convention remain open.

[PDF manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex).

## Reproduction

    python3 tiers.py examples/three-parallels.json
    python3 checks/verify.py

The executable performs the parallel repair in the proof from a rooted
partner that admits a simple representative and records both rooted and projected
defect counts. It implements the repair stage used to connect arbitrary
partners to the simple rooted tier. The construction of the remaining
simple rooted path is given by Janssen et al.'s theorem.

## Lean and Palomar

The Lean draft states the repair bound, its composition with the rooted
bound, the projected edit bound, and the two counting estimates. The
graph transfer and parallel-pair repair are proved in the manuscript.
Six theorem bodies are unfinished. Lean and Comparator compilation were
deferred.

The [standalone Palomar source](submission/palomar-submission.tar.gz)
includes the manuscript, pinned Lean project, Comparator files,
implementation, example, and checks. [SHA-256 checksum](submission/SHA256SUMS).

The-Anh Vu-Le directed the work with OpenAI Codex assistance.
The draft credits the question of van Iersel, Janssen, Jones, Murakami,
and Reichling, and the prior move results of Linz, Wicke, and of
Janssen, Jones, Erdős, van Iersel, and Scornavacca.
