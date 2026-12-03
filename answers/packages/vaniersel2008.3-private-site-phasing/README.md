# Exact perfect phylogeny haplotyping with few singly heterozygous sites

This draft advances [vaniersel2008.3](../../../questions/vaniersel2008.3.json). The input is a ternary genotype matrix. A 2 is a heterozygous site, and $(k,2)$ means at most $k$ such entries in any row and two in any column. Both objectives minimize the number of distinct haplotypes needed to give each row a resolving pair. MPPH adds the unrooted four-gamete condition.

- After deduplicating input rows, let $p$ count columns with exactly one 2. If $p=0$, a feasible matrix has a unique tuple of unordered resolving pairs.
- For general $p$, MPPH is solvable exactly in $O^*(2^p\max(1,p)^p)$ time, even when the row bound $k$ is unrestricted. The algorithm enumerates single-site phase assignments, solves affine parity constraints separately for connected groups of shared sites, and keeps at most one locally optimal generic pattern plus one possible sharing pattern per other group.
- Given a width-$w$ compatibility-graph tree decomposition, a shared algorithm solves PH and MPPH exactly in $O^*(2^{\max(0,k-1)(w+1)})$ time. The PH tractability conclusion at bounded treewidth was already known without a row bound. This draft adds the corresponding phylogeny-constrained optimization result with an explicit joint parameter bound.

The general $(k,2)$ classification for either objective remains open in this investigation. See the [draft PDF](docs/paper.pdf) and [TeX source](docs/paper.tex).

## Source comparison

| Primary source | Exact scope |
| --- | --- |
| [van Iersel, Keijsper, Kelk and Stougie (2008)](https://doi.org/10.1109/TCBB.2007.70232), [full author manuscript](https://pure.tue.nl/ws/files/2364804/625103.pdf) | Section I defines row and column heterozygosity limits and the unrooted four-gamete objective. Theorems 1–2 prove APX-hardness only at $(3,3)$. Theorem 6 covers the MPPH compatibility-clique case with two 2s per column. Section V, published p. 311, asks the $(k,2)$ question. |
| [Cicalese and Milanič (2008), full report](https://noah.nrw/ubbihs/download/pdf/5122895) | Theorem 2 gives polynomial PH for $(*,2)$ compatibility graphs of bounded treewidth without minimizing subject to a perfect phylogeny. Lemma 7's reduced candidate-set argument concerns PH. |
| [Keijsper and Oosterwijk (2015)](https://doi.org/10.1109/TCBB.2014.2352031), [full text](https://pure.tue.nl/ws/portalfiles/portal/3829922/600335388382049.pdf) | Theorem 7 and Corollary 1 cover PH and PH with preselected haplotypes on bounded 2-pastes. Their rooted version fixes members of the output set. It imposes no four-gamete constraint. |
| [Bafna, Gusfield, Lancia and Yooseph (2002), full report](https://csiflabs.cs.ucdavis.edu/~gusfield/pp.pdf) | Sections 3–5 describe forced versus free parity for perfect-phylogeny feasibility and representation of phasings. The optimization here uses the two-heterozygous-row site bound. |
| [Lam, Gusfield and Sridhar, full text](https://csiflabs.cs.ucdavis.edu/~gusfield/fullthreestate.pdf) | Section 1 identifies the equivalence of the four-gamete property and the binary perfect-phylogeny criterion. |

The local catalogue and open and closed PR searches found [PR 12](https://github.com/vltanh/phylogenetics-open-questions/pull/12), which verifies a PH approximation, and [PR 451](https://github.com/vltanh/phylogenetics-open-questions/pull/451), which gives a general MPPH approximation and a kernel using a parity solver for feasibility. The search found no exact optimization result for the stable ID. Primary-literature searches included both objectives, the two-heterozygote column bound, fixed row bounds, treewidth, and phase uniqueness.

## Verification and Lean

Run `python3 checks/verify.py` from this package. It compares both exact optimizers and the affine phasing space against separate direct enumeration on 3,193 exhaustive and 180 seeded instances. These include 445 exhaustive instances without singly heterozygous sites. It also checks six nonclique uniqueness examples, 78 large two-row shared-site components, and four cases in which two such components share a selected haplotype. Reconstructed solutions are checked against each input genotype and the four-gamete test where applicable.

The pinned Lean source and [standalone archive](submission/palomar-source.tar.gz) contain 12 matching Challenge and Solution targets. All library proofs are unfinished. Lean elaboration and Comparator were deferred. Running-time and pseudocode arguments are in the manuscript.

The-Anh Vu-Le directed the investigation. OpenAI Codex developed the arguments, executable checks, manuscript and Lean draft. Leo van Iersel, Judith Keijsper, Steven Kelk and Leen Stougie posed the question.
