# Fixed-tree sitewise parsimony augmentation is NP-complete

For the original temporal model in [jin2009.1](../../../questions/jin2009.1.json), the decision problem is NP-complete even on a height-two base tree depending only on the source vertex count. The alignment has binary sites that may use separate displayed trees. A graph with edge set E and minimum vertex cover size τ gives an instance whose minimum transfer count at the absolute sitewise score lower bound is |E| + τ. The constructed augmentations use only existing internal vertices and have an explicit contemporaneous assignment and a directed topological order.

The same reduction gives APX-hardness for minimizing the transfer budget needed to attain the score lower bound. The base tree is multifurcating. Any transfer in the input model joins existing vertices. [Jin et al., Sections 2 and 6](https://doi.org/10.1109/TCBB.2008.119), [Nakhleh et al., Definitions 4 and 5](https://www.cs.rice.edu/~nakhleh/Papers/CSB05.pdf).

The earlier draft for jin2007.1 treated hardness for a whole-alignment block and gave exact one-transfer search. Its block hardness uses one shared displayed tree, while the construction here supplies a separate switching for each site. The earlier primary formulation in Jin et al. (2007), Section 2.1, explicitly creates transfer endpoints by subdividing base-tree edges. The 2009 paper instead specifies existing vertices. [Earlier PR](https://github.com/vltanh/phylogenetics-open-questions/pull/1302), [Jin et al. (2007), §2.1](https://doi.org/10.1093/bioinformatics/btl313).

- [Draft paper in TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Finite replay](checks/verify.py)
- [Lean definitions](lean/TemporalAugmentation/Defs.lean) and [draft results](lean/TemporalAugmentation/Results.lean)
- [Standalone Palomar source](submission/palomar-source.tar.gz)
- [Formalization scope](docs/FORMAL_SCOPE.md) and [credits](docs/CREDITS.md)

Run the check with Python 3 and its standard library.

    python checks/verify.py

The check exhausts 543 port DAGs, verifies the optimum on all eight three-vertex graphs, and confirms 120 site scores with Sankoff's recurrence. A second test exhausts 2,791 temporally valid augmentations allowing taxon heads on one smaller instance.

The six Lean targets have unfinished proofs. Lean elaboration and Palomar Comparator were deferred.
