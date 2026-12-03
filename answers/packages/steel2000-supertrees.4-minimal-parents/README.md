# Describing every minimally resolved unrooted parent tree

**Claimed mathematical answer to steel2000-supertrees.4.** For each compatible unrooted profile, the construction describes every contraction-minimal tree on the union of its labels whose restrictions refine the inputs. It also returns zero on an incompatible profile. With s distinct nontrivial partial input splits, construction costs 2^{O(s log(s+1))} times a polynomial in explicit input length. The number of taxa can grow arbitrarily at fixed s. The representation gives the exact count, indexed access, polynomial delay after preprocessing and exact uniform sampling. The algorithm has exponential dependence on s.

The source asks for a description of all minimally resolved parents on pp. 363–366, option (iii). The question allows polytomies and multiple parents. An independent published discussion treats the same unrooted examples and develops an excess-free uniqueness criterion. [Original formulation](https://doi.org/10.1093/sysbio/49.2.363) · [Böcker, ch. 15](https://doi.org/10.1007/978-1-4020-2330-9_16)

The manuscript proves the private-split criterion, a unique representation by a labelled internal tree and the paths witnessing each split, and the counting recurrence. The split equivalence theorem and established display convention are prior work. Semple's Theorem 4.6 enumerates minimal parents of rooted triples. Jansson, Rajaby and Sung optimize rooted trees for the minimum number of internal nodes or triplets. Baste and coauthors decide unrooted compatibility with the number of input trees as parameter. [Split systems](https://doi.org/10.1186/1748-7188-9-13) · [Rooted enumeration](https://doi.org/10.1016/S0166-218X(02)00250-0) · [Rooted optimization](https://doi.org/10.3934/medsci.2018.2.181) · [Compatibility decision](https://arxiv.org/abs/1604.03008)

The source catalogue and the open and closed PR titles, descriptions, and branch names were searched for the question ID and variants of minimal unrooted supertrees. PR 589 counts parents for consensus and PR 86 optimizes rooted resolution. The new result directly represents the contraction-minimal unrooted parents. [PR 589](https://github.com/vltanh/phylogenetics-open-questions/pull/589) · [PR 86](https://github.com/vltanh/phylogenetics-open-questions/pull/86)

## Running the reference implementation

From this directory, pass a JSON array of source trees on standard input. Each taxon is a string. Each array joins unordered children at an internal vertex. The outer vertex of each tree has at least three incident branches except for a two-leaf tree. Within a tree each taxon occurs once. Trees can be singleton labels. The profile must have a nonempty union.

```sh
echo '[["a","b",["c","d"]],["a","b","c","d","e"]]' | python checks/parents.py --list
python checks/verify.py
```

The first JSON output line gives the sorted taxon union and the exact count. The example gives two parents. Each following output tree is a list of its internal full splits, represented by the side away from the least taxon. Pendant splits are implicit. Use `--rank i` for zero-based access or `--sample` for a uniform random parent. With no flag, the solver prints the count and labels.

## Manuscript and formalization

The [paper](docs/paper.pdf) and its [TeX source](docs/paper.tex) contain the proofs. The [Lean definitions](lean/MinimalParents/Defs.lean) use the anchor-oriented laminar family of nontrivial full splits to represent a topology. The split equivalence theorem and the restriction argument in Section 1 relate these objects to the original graphs. Input constraints are the distinct nontrivial partial splits from the source trees. Acceptance checks the ordered displacement path for each input through its hull endpoints. The Lean recurrence stores a representative location of the first occupied direction. The Python implementation stores the direction itself.

| Paper | Lean declaration in MinimalParents | Unfinished work |
| --- | --- | --- |
| Lemma 1, criterion | privateCriterion | Prove the equivalence between private witnesses and the loss of display under every proper contraction. |
| Lemma 1, cardinality | edgeBound | Inject internal edges into their private input indices. |
| Theorem 2 | canonical | Prove existence, soundness and uniqueness for the accepted frame and taxon assignment. |
| Theorem 3, counting | exactCount | Prove the dynamic recurrence counts the accepted encodings. |

The four library targets in [Main.lean](lean/MinimalParents/Main.lean) contain explicit `sorry` placeholders. The challenge repeats the same four statements and the solution delegates to the library. Lean and the Palomar comparator have not been run. The bit bounds, unranking and uniform sampling have manuscript proofs. They have no separate Lean declarations. External mathematical review is pending.

## Checks and attribution

- The Python oracle independently enumerated all 236 laminar full split systems on six taxa. All ranks and their multiplicities matched for all 45 single quartets, all 990 pairs and 60 seeded triples, with a star fixing the taxon union.
- The solver returned the two minimal parents in Figure 1 of Steel, Dress and Böcker. Additional checks covered one and two taxa, a star, a multiply witnessed split and the exact count and extreme ranks for 1004 taxa with one quartet and 1000 free labels.
- The TeX manuscript compiled twice with pdfLaTeX. The Palomar metadata parser and static Lean source inspector ran, and all four target signatures matched across library, challenge and solution. The standalone ZIP was checked against its source files, including the manuscript and pinned Lean project.

The-Anh Vu-Le directed the catalogue research. OpenAI Codex developed the construction, proofs, reference implementation and Lean draft. Steel, Dress and Böcker posed the original problem. The cited authors retain credit for the earlier results used or compared in the paper. Independent proof review and kernel checking remain pending.
