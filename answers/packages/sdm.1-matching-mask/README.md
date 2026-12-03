# Exact and stable tree reconstruction from incomplete distances

**Question** `sdm.1`, fast and accurate reconstruction after SDM pooling.

An observed-pair pattern determines every positive binary tree topology exactly when no taxon is incident to two missing pairs. The algorithm uses two observed pair sums on each queried quartet, then inserts leaves by locating the edge consistent with the quartet directions. It takes quadratic time. If the error of each supplied distance is at most η and the smallest internal edge is longer than 4η, this same procedure still recovers the correct topology. The factor 4 is sharp for every nonempty missing matching. Weighted distances may remain ambiguous even when topology is recovered.

- [Draft paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Primary-source audit](docs/SOURCES.md)
- [Python reconstruction](checks/matching.py) and [synthetic checks](checks/verify.py)
- [Lean statement map and unfinished work](docs/FORMALIZATION.md)
- [Standalone source archive](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256)

Run `python -B checks/verify.py` for 8,400 exact reconstructions, 1,192 bounded-error reconstructions and 18 rational ambiguity checks. Run `python checks/package.py` to verify the archive.

The mathematical and software prerequisites are separate from the empirical behavior of pooled SDM. Criscuolo and Gascuel's PhyD* implementation has its own published record for the same question.

The-Anh Vu-Le directed the work, and OpenAI Codex developed the proof, checks and Lean draft. Criscuolo, Berry, Douzery and Gascuel posed the source question. The incremental quartet strategy comes from the cited reconstruction literature. Lean and Comparator execution were deferred.
