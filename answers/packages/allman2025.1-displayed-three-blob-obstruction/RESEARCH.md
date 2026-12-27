# Research record: tree-of-blobs candidates

## allman2023.6: stopped before duplicating a published theorem

The catalogue says that no cut-edge length identifiability beyond level 1 is known. This is too broad. [Allman, Baños, Garrote-Lopez and Rhodes (2024), §5.1, Proposition 22](https://doi.org/10.1007/s11538-024-01339-4) explicitly applies to **any network, regardless of level**: an edge defined by a set of four taxa has length `t = −log(3 CF_discordant)`. An extension based only on such a witness quartet is therefore prior art. Identifiability for arbitrary cut edges incident to complex blobs remains open; this package does not claim it.

## tinnik.6: model-transfer identifiability is already known

[Allman, Ané, Baños and Rhodes (2025), §5.3.1, Proposition 5.1](https://doi.org/10.1007/s11538-025-01545-8) proves generic tree-of-blobs identifiability under DT, independent inheritance NMSC and common inheritance NMSC. Thus a proposed generic DT/common-inheritance transfer theorem would duplicate published work. Nongeneric DT support recovery and finite-sample implementations could still be useful, but were not pursued here.

## allman2025.1: selected

The same paper's §5.6 explicitly leaves open whether A-3blob holds under DT by other methods. Its Definition 8 makes DT a **global displayed-tree choice**, not independent parental choices for repeated lineages. The catalogue narrows the question to quartet CFs. The explicit two-switching graph in this package gives equality of the full rooted topological distribution for a root-outside family, so settles the CF obstruction without relying on failure of a particular invariant.

The metric counterpart answers a richer-data question: a triangle has negative covariance between its two non-hybrid tripod arms, even with independent pendant decorations. Published Lemma 2.3 gives a three-sunlet subnetwork in every nontrivial binary three-blob. Polynomial specialization then gives generic detection for metric DT data at arbitrary level. This distinction between topological and metric data is essential.

An independent source audit also established the broader consequence: metric A-3blob, together with the source's Propositions 5.1--5.3, Lemma 4.2 and Theorem 4.5, upgrades its generic DT reconstruction conclusion from binary C5 to C4 networks. The paper states this as Corollary 12 with one sample per taxon and the full metric law. Recoverable lengths are in substitutions per site, for internal tree edges inside blobs. This consequence uses the source's precise C4 class definition and excludes finitely many induced-subnetwork generic exceptions; the cited reconstruction theory is not claimed formalized in the Lean package.

A GitHub PR search for `allman2025.1` found no earlier package when this work began. The source review checked DT Definition 8, A-3blob in §4, §5.6, and Lemma 2.3 in full. No author was contacted.

## Remaining work

- Compile the reviewed Lean draft and run the independent Comparator and NanoDa.
- Formalize general graph-to-port pruning and the published sunlet reduction if a full graph-level formal theorem is desired.
- Quantify empirical covariance uncertainty; the current population criterion is not a calibrated finite-sample test.
- Study shared rate variation and gene-tree estimation errors, which can introduce nonzero covariance under a trivial blob.
- Describe the exceptional algebraic sets for individual higher-level three-blob topologies and seek pointwise identification there.
