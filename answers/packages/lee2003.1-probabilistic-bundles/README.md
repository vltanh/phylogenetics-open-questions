# Posterior confidence for aligned fragments on a partial-order graph

[PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone Palomar source](submission/source.tar.gz)

The model emits masked aligned fragments from an unknown partition into latent bundle paths on a fixed graph. A topological pass integrates each bundle's likelihood over the entire path space. The subset recurrence reports exact co-bundling and path-feature occupancy probabilities, with no percentage-identity rules for the assignments. The same recurrences give conditional samplers for the partition and the template paths.

The graph and observation coordinates are fixed. The exact partition calculation is exponential in the number of fragments. The result is partial progress toward a general replacement for heaviest bundling. The catalogue also records Bayesembler as a published probabilistic counterpart for candidate transcript paths.

Run `python checks/verify.py` for 9,120 exact graph-integral comparisons, 456 partition normalizers and 688 confidence events. Six draft Lean statements have unfinished proofs. Lean compilation and Comparator are deferred. [Credits and proof scope](docs/CREDITS.md)
