# Exact and stable tree reconstruction from incomplete distances

The motivating question is `sdm.1`, reconstruction after SDM pooling.

An observed-pair pattern determines every positive binary tree topology exactly when no taxon is incident to two missing pairs. The algorithm uses two observed pair sums on each queried quartet, then inserts leaves by locating the edge consistent with the quartet directions. It takes quadratic time. If the error of each supplied distance is at most η and the smallest internal edge is longer than 4η, this same procedure still recovers the correct topology. The factor 4 is sharp for every nonempty missing matching. Weighted distances may remain ambiguous even when topology is recovered.

- [Draft paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Primary-source audit](docs/SOURCES.md)
- [Python reconstruction](checks/matching.py) and [synthetic checks](checks/verify.py)
- [Lean statements and scope](docs/FORMALIZATION.md)
- [Standalone source archive](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256)

Run `python -B checks/verify.py` for exact reconstruction, bounded-error reconstruction and rational ambiguity checks. Run `python -B checks/package.py` to verify the archive.

Lean proves availability of two quartet sums and correct decoding given the four-point gap. The manuscript establishes the graph-to-quartet bridge, global reconstruction and sharp radius.
