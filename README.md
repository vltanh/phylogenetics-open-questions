# Counting bounded-level networks in the original generator convention

**Claimed** for `gambette2009.2`. Gambette, Berry and Paul proposed using their canonical decomposition of phylogenetic networks into generators to count networks at level k. Their directed multigraphs allow parallel arcs and unlabelled sink hybrids. Even one label and level one allow infinitely many networks. The paper gives an exact coefficient algorithm by named ordinary leaves and total hybrids, retaining unlabelled subgraphs in the symmetry calculation. [Original formulation, Section 3](https://doi.org/10.1007/978-3-642-02441-2_26)

For the related simple convention requiring at least two outgoing bridges per nontrivial blob and ordinary leaves only, we give an all-level rational head formula and exact Lagrange coefficient extraction. It evaluates the head counts in Stufler's published composition equation. Our rank-three numerator and counts extend the explicit level-one/two formulas of Bouvel, Gambette and Mansouri. With level at most three, the labelled totals for one through six leaves are 1, 210, 135,888, 146,509,248, 221,136,275,265 and 429,134,798,234,790. The associated inverse radius of convergence is approximately 431.23512629. [Stufler](https://doi.org/10.1002/rsa.21065) · [Bouvel, Gambette and Mansouri](https://doi.org/10.1007/s00285-020-01543-5)

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Primary sources](docs/CREDITS.md) · [Check and proof status](docs/REPORT.md) · [Standalone Palomar source](lean/palomar/GeneratorEnumeration/formalization.yaml)

## Count exact instances

```sh
python algorithm/count.py original --level 3 --leaves 4 --rank 4
python algorithm/count.py reduced --level 3 --leaves 6
python algorithm/count.py reduced --level 3 --leaves 6 --rank 5
python checks/verify.py
```

The first field of each output line is the ordinary taxon count. With a rank bound, the following fields enumerate exact total hybrid counts from zero to the bound. Without a rank bound, the reduced mode sums all possible ranks. The root may be a singleton atom. To impose degree two strictly at the top, subtract the one atom at one taxon and rank zero. Fixed-level tables have polynomial coefficient complexity; generating an uncached high-level catalogue is expensive as k grows.
