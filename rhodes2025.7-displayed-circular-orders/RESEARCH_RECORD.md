# Selection and novelty record

Question: **rhodes2025.7**, the authors' proposed extension of circular blob order beyond outer-labeled planar networks. Source: John A. Rhodes, Hector Baños, Jingcheng Xu and Cécile Ané, *Identifying circular orders for blobs in phylogenetic networks*, DOI [10.1016/j.aam.2024.102804](https://doi.org/10.1016/j.aam.2024.102804), especially Sections 4–7. Local source checked against arXiv:2402.11693v2.

## Why this question

The question had no existing question directory in the root's repository/PR audit. Already worked tree-of-blobs items, the LogDet-anomaly question and the rare-route estimation-barrier question were excluded. This 2025 question was selected after that exclusion pass; it is not represented as a long-standing unsolved problem.

Its requested direction is precise: some non-outer-labeled planar blobs share a sunlet's biological data and should still carry meaningful order information. A generic definition of split circularity alone would add little. The selected result therefore includes direct recognition on an arbitrary network, a complete ambiguity representation, an obstruction, a parameter-uniform characterization, and an explicit family outside the original topological class.

## What is proposed as new

The network-level combination of an O(v⁴) implicit displayed-quartet oracle and an O(n⁴)-size signed system on a single displayed tree yields O(n⁴v⁴) recognition and exact enumeration of all common displayed-tree circles. This avoids listing exponentially many switchings. The literal quartet-to-two-rotation reduction also connects the graph computation to the precise finite model in Lean.

The positive DT mean-distance theorem identifies the *entire* common-order set at every interior parameter point whenever that set is nonempty. The fixed-order converse characterizes exactly which graph orders work uniformly for all positive DT parameter choices, with a constructive open-set violation otherwise.

## Credited background and adjacent work

- Rhodes et al. already prove uniqueness and data identifiability on outer-labeled planar blobs, and already describe the arbitrary-funnel indistinguishability mechanism. Our butterfly family makes that mechanism literal and arbitrary-level; it is not claimed as the discovery of funnel indistinguishability.
- Circular split systems, PC/PQ-tree representations and positive sums of circular tree metrics are classical. Their existence alone is not the result claimed here.
- Kevin Liu, *Characterizing Planar Tanglegram Layouts and Applications to Edge Insertion Problems*, EJC 30 (2023), P2.32, DOI [10.37236/11299](https://doi.org/10.37236/11299), and *The flip graph on planar layouts of a planar tanglegram is almost a hypercube*, Discrete Mathematics 349 (2026), 114815, DOI [10.1016/j.disc.2025.114815](https://doi.org/10.1016/j.disc.2025.114815), describe two-tree flip ambiguity. The generic power-of-two phenomenon is not claimed independently of this literature.
- Fortune, Hopcroft and Wyllie, *The directed subgraph homeomorphism problem*, TCS 10 (1980), 111–121, DOI [10.1016/0304-3975(80)90009-2](https://doi.org/10.1016/0304-3975(80)90009-2), supplies the classical fixed-number DAG disjoint-path approach. The four-token oracle specializes its frontier principle to unknown disjoint-fork roots.
- Scornavacca, Zickmann and Huson, *Tanglegrams for rooted phylogenetic trees and networks*, Bioinformatics 27 (2011), i248–i256, DOI [10.1093/bioinformatics/btr210](https://doi.org/10.1093/bioinformatics/btr210), studies network layout optimization with a different semantics; it does not state the current exact all-switchings recognition theorem.
- *Distinguishing Phylogenetic Level-2 Networks with Quartets and Inter-Taxon Quartet Distances*, DOI [10.1007/s11538-025-01549-4](https://doi.org/10.1007/s11538-025-01549-4), gives positive circular-distance results and canonical recovery for a restricted level-2 class. This is relevant surrounding progress, not an arbitrary-network all-displayed-tree recognizer.
- The repository's earlier `dress2008.4` PR #106 concerns noisy circular-order optimization and Hamiltonian-cycle/TSP structure. It is not reused as an unsolved question. The earlier `gambette2012-quartets.1` PR #51 uses undirected quartet semantics; its graph oracle is not silently substituted for the switching/DAG oracle here.
- The root audit found a prior all-level galled NANUQ draft. Its supplied-order support criterion is credited as adjacent prior progress; this package does not claim that criterion as new.

Primary-source searches covered the exact phrases “all displayed trees” with “circular”, common circular-order recognition, tanglegrams and quartet DAG display. They did not locate the same arbitrary-network theorem. This limited audit cannot rule out every unpublished or differently worded result. Independent novelty review remains appropriate.

## Routes parked

1. A stronger common-split formula for the ambiguity count was experimentally plausible, but proving its graph interpretation would delay the useful algorithm. The final theorem uses the fully justified signed-component count.
2. In 10,000 exploratory random networks, a bound of at most two displayed topologies on every quartet coincided with global circularity. This is **not proved or claimed**; global signed-system consistency remains an explicit check.
3. Independent-lineage MSC, logDet, full network topology recovery and general finite-sample locus bounds are outside this package. The stated error theorem requires a quartet-mass margin.

## Remaining work

Compile and repair the source-reviewed Lean draft; formalize the graph oracle and graph/model interfaces; seek human mathematical and novelty review; assess practical scaling and noise models. The current exact Python recognizer is a prototype, not a benchmarked genome-data pipeline.
