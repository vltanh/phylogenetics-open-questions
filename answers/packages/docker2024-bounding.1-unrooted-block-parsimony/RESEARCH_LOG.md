# Network-parsimony research record

Started 2026-11-29 and updated 2026-11-30. Primary question: `docker2024-bounding.1`; also addresses `.2`.

## Selection and stopped older routes

1. **`jin2007.1`, `jin2009.1`, `nakhleh2005-reconstructing.2`: screened first.** The 2007 primary paper proves hardness of scoring a fixed network (PSPN), but explicitly leaves the fixed-tree augmentation problem FTMPPN open. That scoring hardness does not itself prove augmentation hardness. No complete reduction respecting the biological augmentation model was established during this pass. The separate empirical assumption that optimal k-edge augmentations are nested also warrants a careful future counterexample study. Parked without a false closure claim.
2. **`docker2024-bounding.1`: selected.** Its exact requested unrooted factor has a short direct graph proof through spanning trees and cycle blocks. It has a complete mathematical argument, a useful approximation algorithm, and a literal family showing optimality of the factor for arbitrary displayed trees.
3. **`docker2024-bounding.2`: strengthened simultaneously.** The same exchange count also applies to nonbinary rooted switchings. With arbitrary indegree, their reticulation-per-block parameter and the unrooted cycle-rank parameter are distinct.

## Primary sources read and checked

- Döcker, Linz and Wicke, *Bounding the Softwired Parsimony Score of a Phylogenetic Network*, BMB 86, 121 (2024), DOI https://doi.org/10.1007/s11538-024-01350-9. Full text https://pmc.ncbi.nlm.nih.gov/articles/PMC11341636/. Read definitions, Theorem 4, switching/spanning-tree relationship, Sections 8-9 and the exact future questions. The original result is `(k+1)` multiplicative, not an additive `k+1` gap.
- Jin, Nakhleh, Snir and Tuller, *Efficient parsimony-based methods for phylogenetic network reconstruction*, Bioinformatics 23(2), e123-e128 (2007), DOI https://doi.org/10.1093/bioinformatics/btl313. Full source https://academic.oup.com/bioinformatics/article/23/2/e123/203275. Distinguishes PSPN hardness and FTMPPN future work.
- Kelk, Pardi, Scornavacca and van Iersel, *Finding a most parsimonious or likely tree in a network with respect to an alignment*, JMB 78, 527-547 (2019), DOI https://doi.org/10.1007/s00285-018-1282-2. Corollary 2 establishes APX-hardness with gaps for the common-tree alignment objective; it does not exclude a constant-factor approximation. Wildcard semantics are explicit here.
- Frohn and Kelk, *A 2-approximation algorithm for the softwired parsimony problem on binary, tree-child phylogenetic networks*, AOR 345, 125-145 (2025), DOI https://doi.org/10.1007/s10479-024-06452-0. Its tree-child result is different from the unrestricted unrooted/nonbinary level bound here.
- Scornavacca and Weller, *Treewidth-based algorithms for the small parsimony problem on networks*, DOI https://doi.org/10.1186/s13015-022-00216-w. Existing exact parameterized algorithms and their distinction from this approximation were checked.

Targeted searches on 2026-11-29 for the source title together with unrooted, nonbinary, spanning-tree, approximation and 2025/2026 found the original open directions and adjacent work, but no checked later primary source answering these precise extensions. This is a limited priority search, not a guarantee of originality.

## Key mathematical review points

- A spanning tree restricted to a block is connected: for each edge in the block, its fundamental cycle with the reference-tree path forces that path to remain in the block; replace every edge of a block path.
- Therefore the complement within that block has exactly its cycle-rank cardinality. One-edge bridges have rank zero.
- The coloring transfer is valid before minimization and for zero local scores. Inactive blocks cannot create new changing target edges.
- All compared spanning graphs share the same vertex and feasible-state sets. Missing data are sets of allowed states, not indel event costs.
- Suppression and extension require unlabelled internal vertices to be unconstrained. This is stated in the ordinary phylogenetic bridge.
- Directed nonbinary switchings differ in at most one chosen incoming arc per reticulation; arbitrary indegree does not force use of the larger undirected rank parameter.
- A sharp cubic ladder has `6k+2` vertices, `7k+1` edges and `2k+2` leaves. The formal uniform witness is a simpler nonbinary fan; the stronger cubic topology is an explicit paper/check construction.

## Reproduction and scope

`checks/solver.py` is a standard-library reference implementation. `checks/verify.py` checks it against exhaustive spanning-tree/assignment enumeration on small graphs and verifies the uniform witness constructions over finite ranges.

The pinned build passed using Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The library and Solution audits covered the 21 targets in each copy and report only `propext`, `Quot.sound`, and `Classical.choice`. Local Comparator accepted all targets with the default Lean kernel and NanoDa disabled. `lean/scripts/sync_palomar.py --check` checks exact target headers and definition copies. The manuscript supplies the ordinary block identification, display correspondence, and runtime analysis. The Lean library proves native SimpleGraph tree-cardinality budgets.

No external Palomar submission, human peer review or author contact was made. Formalizing the remaining ordinary-graph bridge and obtaining external mathematical and priority review remain open. No general FTMPPN closure is claimed.

## Independent review before PR

The root agent and a separate sibling agent reviewed the piecewise graph bound,
zero-score case, minima, rooted reticulation injection, and sharp constructions.
A separately written root checker passed 40 small graphs, 369 spanning trees,
674 block restrictions and 640 allowed-state instances. The package's own exact
checks were independently rerun. A separate exhaustive enumeration gave
switching scores 1 and 2 for a binary character on networks with a single
reticulation of indegree 2 through 8. The reticulation's block has cycle rank
one less than its indegree. Iterative Tarjan traversal also passed a
10,000-vertex path and cycle, avoiding Python recursion limits.

Review qualified the spanning-tree replacement argument for unrestricted graph
families and distinguished the q=1 tree from the nontrivial fan blocks. It
repaired generated theorem headers that had stopped at named-argument ':='
tokens, confirmed all 21 complete Challenge/Solution statements, and checked
the project identity and official v0.4 metadata. Native SimpleGraph tree
cardinality is formalized; ordinary-block identification and the phylogenetic
display bridge remain the explicit paper-level boundaries.
