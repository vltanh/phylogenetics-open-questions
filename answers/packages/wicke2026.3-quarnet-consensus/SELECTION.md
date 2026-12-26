# Consensus from induced quarnets

[Wicke, Baños, Holtgrefe, Allman, Ané and Gascuel](https://doi.org/10.64898/2026.10.31.763369) discuss consensus from four-taxon frequencies in Section 4, page 31. They point out that reticulation structure can be lost without constraints. The candidate class here consists of simple binary triangle-free semi-directed level-1 networks, including trees. A specified outgroup, common tree of blobs and common hybrid placements are unnecessary.

[Squirrel](https://doi.org/10.1093/molbev/msaf067) defines the triangle-free restrictions and a weighted consistency score. Its reconstruction theorem covers the full compatible information from one network. [Huber et al.](https://doi.org/10.1007/s11538-025-01510-5) study determination from quarnets. Here all input frequencies, including multiple distinct answers on the same taxon subset, contribute to the objective. For a single observation per quartet the loss is its weight times the disagreement indicator. Summed over graphs it is the total Hamming distance.

The [anchored compatibility question](https://github.com/vltanh/phylogenetics-open-questions/pull/49) asks for simultaneous display. The median problem allows incompatible profiles. The [Kemeny hardness theorem](https://archives.iw3c2.org/www10/cdrom/papers/577/) for four full lists provides the starting problem for the reduction. The [projection argument](docs/independent-review.md) explains why changing the candidate’s topology cannot bypass its threshold.

The guarantees are specific to triangle-free views and the stated network class. They give no rule for recovering locations of contracted triangles or for constructing higher-level blobs.
