# Local density for rooted triplet compatibility

The [manuscript](docs/paper.pdf) gives a polynomial-time construction for each fixed network level when every biconnected block of the taxon co-occurrence graph has at most logarithmically many missing triples. This answers both `to2009.6` and `habib2012.5`. The padding reduction gives hardness with at most $n^\epsilon$ missing triples for every fixed positive level and $\epsilon>0$.

The [Python driver](algorithm/local_density.py) takes the taxa, the required triplets, and a dense solver as a callback. The callback returns a local witness or `None` if no witness exists. The driver returns a recipe for leaf substitution and disjoint joins of the local witnesses.

The [Lean package](lean/TripletDensity/Results.lean) proves unique block assignment, the exact completion count, the extension criterion under cell coverage, and the padding properties. Run `lake build` from `lean/`. The manuscript proves the network restriction, gluing, and complexity results.
