# Source and literature guide

## Enumeration problem

Philippe Gambette, Vincent Berry and Christophe Paul, [Quartets and unrooted phylogenetic networks](https://doi.org/10.1142/S0219720012500047), *Journal of Bioinformatics and Computational Biology* 10 (2012), 1250004. See the [author manuscript](https://igm.univ-mlv.fr/~gambette/2010GambetteBerryPaul.pdf).

* Section 2 rules out multiple edges. Definition 2 specifies the degree and labeling conditions and bounds deletions per blob. The source excludes small nontrivial blobs. The algorithm allows triangles as well.
* Definitions 3 and 4 identify the linkage test for four distinct leaves. Theorem 3 performs one linkage test per candidate pairing. Section 8, p. 20, asks for preprocessing to reduce listing time to fourth order. The source's generator discussion already supplies the cubic degree count.
* A two-port diamond has four vertices and cycle rank two. Chains of these blobs keep level and taxon count fixed. The separate input cost in the [paper](docs/paper.pdf) is necessary in the bounded-degree adjacency model.
* Reconstruction from quartet data is a different question. For a reconstruction result at level one see [Keijsper and Pendavingh](https://doi.org/10.1007/s11538-014-0022-z).

## Ingredients for the uniform bound

[Mehlhorn, Neumann and Schmidt](https://arxiv.org/abs/1211.6553v3), Lemmas 11 and 15, give the cactus of two-edge cuts and linear construction. In a nontrivial bridgeless blob with a port, the internal degree of the port is two. Hence the blob has the edge connectivity needed here. Each nonsingleton class acquires virtual edges at its incident cycles.

[Nadara, Radecki, Smulewicz and Sokołowski](https://doi.org/10.4230/LIPIcs.ESA.2021.71) and [Georgiadis, Italiano and Kosinas](https://doi.org/10.4230/LIPIcs.ESA.2021.47) give linear-time enumeration of three-edge cuts in a three-edge-connected graph. The input to this step is a simple cubic torso. The triple bond has its own test. Rooted shores are laminar. Ordering the cut occurrences of each edge builds the copies used in the oracle.

[Humeau and Pous](https://arxiv.org/abs/2505.16431v2), Theorem 1.2, give the prescribed-frame form of the two paths theorem. A maximal failure for the specified pairing has a web with those terminals in alternating order on its frame. The small-neighborhood argument bounds the clique filling each triangle. [Brinkmann](https://doi.org/10.26493/1855-3974.2334.331) gives a proof of Whitney's embedding uniqueness theorem. A plane embedding for each planar zone suffices. [Boyer and Myrvold](https://doi.org/10.7155/jgaa.00091) give a linear embedding algorithm.

The [lowest common ancestor](https://doi.org/10.1007/10719839_9) and [level ancestor](https://doi.org/10.1016/j.tcs.2003.05.002) results of Bender and Farach-Colton allow constant-time path navigation after linear preprocessing. With these primitives each queried edge copy in a candidate zone is found by inspecting one cubic vertex.

## Fixed-level context

[Bagan](https://doi.org/10.1007/11874683_11) and [Amarilli, Bourhis, Jachiet and Mengel](https://doi.org/10.4230/LIPIcs.ICALP.2017.111) provide the bounded-treewidth MSO enumeration background. Applying that machinery to two complementary vertex sets supporting the paths gives an abstract approach at any fixed level. The generator table is an explicit alternative. The uniform algorithm uses edge cuts of bounded size even when the level grows.
