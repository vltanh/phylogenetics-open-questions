# Genotype removal when distinct heterozygous supports intersect in at most one site

**Partial answer to `gramm2003-consensus.34`.** Let the support of a genotype be its set of heterozygous sites. On matrices in which any two *distinct* supports intersect in at most one site, Minimum Genotype Removal has a constructive algorithm in $O(4^k\operatorname{poly}(n,m))$ time for $n$ individuals, $m$ sites and deletion budget $k$. There is no bound on the size, number or multiplicity of the supports. Feasibility on this class is characterized by feasibility of every submatrix of at most four rows. The bound four is sharp for either ancestral convention.

## Question and prior work

Jens Gramm asks for fixed-parameter tractability in the number of deleted individuals on an arbitrary completely observed ternary genotype matrix. Each 0 or 1 specifies that allele on both haplotypes, and a 2 specifies opposite alleles at that site. After deleting at most $k$ rows, we seek two binary haplotypes per surviving row which together admit a perfect phylogeny. Repeated genotypes represent separate individuals. The proof below handles a free ancestor and any prescribed binary ancestor. In the latter case include the ancestor as an immutable binary row. [Gramm, §10.1.2, pp. 172–173](https://d-nb.info/973911271/34#page=186)

Eskin, Halperin and Karp give the binary site-pair test for the underlying tree. For an unrooted binary perfect phylogeny, every pair of sites must omit at least one of the four possible binary patterns among the resolved haplotypes. One can see sufficiency by rooting at an observed profile and orienting each site relative to its root bit. The sets of rows carrying the other allele are then pairwise disjoint or nested, so their inclusion tree realizes the sites. Including a prescribed root among the observed profiles gives the corresponding rooted test. Their Theorem 6.1 maps Minimum UnCut to genotype removal. Gramm mentions a reverse reduction, but the cited theorem gives the graph-to-matrix direction. Wernicke's Theorem 7.9 also gives that direction and specifically leaves a parameter-preserving reverse reduction open. [Eskin, Halperin and Karp, Lemma 2.1 and §6](https://web.cs.ucla.edu/~ehalperin/cozygene/publications/papers/hap-jbcb.pdf) · [Wernicke, §7.3.1](https://wwwmayr.in.tum.de/forschung/BFAM/material/snp_dipl.pdf#page=115)

Gramm, Nierhoff, Sharan and Tantau use the path traced by an individual's heterozygous sites and characterize path phylogenies via an all-2 genotype. We apply this observation separately to each support. Their problem concerns recognition and missing entries, while the deletion parameter here counts fully observed individuals. [Gramm et al., §2, Theorem 2.2 and Problem 2.4](https://www.cs.tau.ac.il/~roded/articles/pph.pdf#page=4)

A search of the catalogue, package map, PR label audit and the live open and closed PRs for the question ID and “genotype removal” located PR 684. Its manuscript gives bounded branching when each row has at most two heterozygous sites, and unrestricted branching after enumerating the phases of wider rows. The present class includes every matrix with support size at most two. Even disjoint supports of arbitrarily large sizes now require no phase enumeration. PR 684 also constructs an odd-cycle family with unbounded minimal obstructions using three-site supports. Neighbouring edges in that construction share two sites, the common vertex and the auxiliary site. Thus increasing the allowed intersection from one to two already destroys the uniform four-row characterization. The FPT question on arbitrary inputs remains unresolved here. [PR 684, manuscript at its inspected head](https://github.com/vltanh/phylogenetics-open-questions/blob/f74fc7aa8101e54965dbedd96b6e3662c4645fe8/answers/packages/gramm2003-consensus.34-phase-obstructions/docs/paper.tex)

## Characterization and proof

For a pair of sites, collect all patterns forced by rows with a homozygous entry on at least one of the two sites. Such a row has either one or two forced patterns. If all four occur, one owner per pattern gives at most four incompatible rows. This check includes the ancestral row when specified.

Now group rows by their exact support. Fix a group with support $H$ of size at least two and choose one member as its anchor. Every row outside the group has at most one heterozygous coordinate on $H$. Thus its projected haplotypes on $H$ are fully determined as an unordered pair. Collect their distinct binary profiles into $P_H$, keeping one row owner for each.

In any compatible resolution the two anchor haplotypes are complementary on $H$. Every site of $H$ changes on the tree path between them. Each site changes at most once in the tree, so any branch off that path preserves its attachment point's $H$-profile. Subdividing edges that change multiple sites, the whole tree projects onto a shortest Hamming-cube path between complementary endpoints. Hence all points in $P_H$ must lie on such a path.

Conversely, suppose the forced-pair check passes and for every group, $P_H$ lies on a shortest path between complementary endpoints. For each group use those endpoints as the two haplotypes on $H$ for every group member, keeping its prescribed alleles elsewhere. Phase singleton supports arbitrarily. Consider any pair of sites. If they belong to some common support, that support is unique among distinct supports. On this pair every row therefore has projections coming from the group's path. Along a shortest path each bit changes once, so a pair can assume at most three states. If no support contains the pair, every projection was already covered by the forced-pair check. The assembled rows meet the four-gamete test on every site pair. This proves sufficiency without requiring the paths chosen for different groups to lie in a prescribed common topology.

### Finding a path or a four-row obstruction

For an empty $P_H$ take an arbitrary pair of complementary endpoints. Otherwise choose $x,y$ at maximum Hamming distance in $P_H$ (a singleton permits $x=y$). Let $D(z)$ be the set of sites where $z$ and $x$ differ.

1. If $D(z)$ contains a coordinate outside $D(y)$, then $z$ does not lie between $x$ and $y$ on a shortest path. Since $x,y$ are a diameter pair and the three profiles are distinct, neither $x$ nor $y$ can lie between the other two either. No Hamming geodesic contains all three. Their owners together with the anchor give at most four rows witnessing incompatibility.
2. Suppose every $D(z)$ is contained in $D(y)$. Sort the points by increasing $|D(z)|$. If two consecutive sets are incomparable, choose a site in each set difference. Relative to $x$, the profiles $x,y$ give patterns 00 and 11 on these sites, and the two incomparable profiles give 10 and 01. These four forced profiles certify incompatibility using only their owners.
3. Otherwise the sorted differences form an inclusion chain. Starting at $x$, flip newly added sites in chain order, then all sites outside $D(y)$. This constructs a shortest path from $x$ to its complement through every point.

If the immutable ancestor occurs among the witnesses, the certificate requires at most four *deletable* rows, with the ancestor understood throughout. The support condition persists when rows are deleted. At a conflict branch on each deletable witness, spending one unit of budget in each branch. Every feasible repair must take one of these choices. The depth is at most $k$ and every node has at most four children. All forced-pair scans, diameter searches and inclusion tests are polynomial in the matrix dimensions. A feasible leaf supplies the haplotype pairs constructed above. A depth-first traversal uses polynomial space.

Sharpness holds for the four rows `222`, `100`, `010`, `001`. The anchor requires one path through the three unit vectors, which have pairwise Hamming distance two and cannot all lie on one geodesic. Deleting the anchor leaves a star. Deleting a unit vector allows a geodesic through the other two and the zero vector, extendible to complementary endpoints. This also proves minimality with the zero ancestor prescribed.

## Reproduction and attribution

Run the following from this directory with Python 3.10 or later. The first command finds a repair and reports the zero-based row indices and the survivors' haplotypes. A null result means the budget is insufficient. The second command checks the algorithm against independent exhaustive enumeration of row deletions and individual phase choices.

```sh
python repair.py 1 222 100 010 001 --ancestor 000
python verify.py
```

The checks passed 23,203 matrix/budget/ancestor comparisons. They include exhaustive multisets on two sites up to four rows with every ancestral choice, exhaustive admissible multisets on three sites up to three rows with a free or zero ancestor, all subinstances of the sharp example, and 400 seeded cases on five sites. The latter include support sets of size three intersecting at one site. Inputs outside the theorem's class are rejected.

The Formal Phylogenetics project supplied the stable question ID and the previous submission. At the user's direction, OpenAI Codex developed the support-wise characterization, proof, code and tests and checked the cited sources. The result is a research claim without independent mathematical review or Lean verification.
