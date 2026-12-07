# Projected tail transfers in semi-directed network tiers

In the Linz–Wicke convention, each fixed-reticulation tier with at least two leaves is connected under projected rooted tail transfers that admit parallel arcs. The tier diameter is `Θ(n+r)` for `n` leaves and `r` reticulations. The construction covers parallel arcs and the exceptional root loop. The same bounds apply to the nontrivial one-leaf tiers. Under ordinary cut-edge transfers, the full tiers with at least two reticulations are disconnected because the cycle ranks of the components separated by bridges are invariant.

[PDF manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex).

## Reproduction

```sh
python3 tiers.py examples/three-parallels.json
python3 checks/verify.py
```

The executable implements parallel repair from a rooted partner that admits a simple representative and reports rooted and projected defect counts. The checker covers the repair, the exceptional rooted path, and the cycle-rank witnesses. Janssen et al.'s rooted tail theorem supplies the remaining simple path.

## Lean and source archive

Lean proves the repair and projection budgets given local bounds, telescoping of the parallel defect, and growth of balls subject to a degree bound. The graph operations, cut-edge obstruction, and sharp asymptotic diameter are manuscript results.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/TailTier/comparator.json
```

The [standalone source archive](submission/palomar-submission.tar.gz) includes the manuscript, pinned Lean project, Comparator files, implementation, example, and checks. [SHA-256 checksum](submission/SHA256SUMS).

Van Iersel, Janssen, Jones, Murakami, and Reichling posed the question. Linz and Wicke supplied the semi-directed convention and CET results. Janssen, Jones, Erdős, van Iersel, and Scornavacca supplied the rooted tail bound. The-Anh Vu-Le directed the research.
