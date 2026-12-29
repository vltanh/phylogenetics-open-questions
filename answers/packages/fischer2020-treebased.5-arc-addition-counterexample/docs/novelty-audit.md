# Novelty and scope audit

**Question:** `fischer2020-treebased.5`, Conjecture 6.6 of Fischer and Francis (2020).
**Audit date:** 2026-11-30. **Base commit:** `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Repository search

The main checkout and all **308 fetched remote references** were searched for
`fischer2020-treebased.5`, `Conjecture 6.6`, ordered-antichain terminology, and combinations
of arc addition and tree-basedness. `questions.tsv` itself was excluded from substantive
prior-work hits. The raw record is `checks/repository_audit.json`.

There were no relevant hits. The 568 occurrences of Conjecture 6.6 in
`bienvenu2022.3-ancestral-lineage-limit` concern a different conjecture and were excluded.

GitHub issue/PR search on this repository returned no results for each of:

- `"fischer2020-treebased.5"`
- `"arc addition"`
- `"tree-based" "6.6"`

The parent task separately screened known prior geometry work, including Huber LST
extrema, Asano distance fingerprints, Cardona isomorphism, Moulton distance moments,
Forcey Kalmanson metrics, Gambette split multiplicities, Janssen head moves and Durell
facets. Those questions were not selected.

This audit covers fetched branch heads and searchable GitHub issue/PR text. It does not
claim to recover deleted, inaccessible or unindexed historical material.

## Source question

[Fischer and Francis, *How tree-based is my network? Proximity measures for unrooted
phylogenetic networks*](https://doi.org/10.1016/j.dam.2019.12.019), Discrete Applied
Mathematics 283 (2020), 98–114. The [author preprint](https://arxiv.org/pdf/1906.06163v4)
was read through the rooted-network definitions, Lemma 6.2, Figure 14 and Conjecture 6.6.

The source conjecture has two assertions: existence of a same-leaf-set arc augmentation,
and `ℓ≤e≤2ℓ`. The primary draft disproves the upper inequality by `ℓ=1`, `e=3`. The
existence assertion and lower inequality receive handwritten proofs in the extension
notes, with their formalization limitations stated.

The operation subdivides two distinct current arcs by fresh tail/head vertices, inserts
a directed linking arc, and requires acyclicity. The source counts ordered pairs
of distinct arcs within each addition. Figure 14’s alternative subdivides the same
underlying arc on different steps. The lower-bound proof permits each step to use
any current arc, including a segment of an earlier subdivision or a previously added
linking arc. Figure 14 also confirms that one-leaf binary networks are in scope.

## Literature searches

Searches used both available web indexes on 2026-11-29/30, including:

- `"Conjecture 6.6" "Fischer" "Francis"`
- `"Conjecture 6.6" "tree-based"`
- `"tree-based" "arc additions" conjecture`
- `"tree-based" "edge-addition" conjecture`
- the exact article title with edge-addition and conjecture terms
- rooted edge-addition tree-based networks
- later tree-based proximity, zig-zag decomposition and support-network papers

No prior resolution of this upper inequality was found. A secondary open-problem index
still lists the edge-addition conjecture as open, but that is not treated as proof of
novelty.

## Related primary literature and its role

| Work | What was checked | Effect on the present claim |
| --- | --- | --- |
| [Francis, Semple and Steel (2018)](https://doi.org/10.1016/j.aam.2017.08.003), *New characterisations of tree-based networks and proximity measures* | Established leaf-surplus/path-cover proximity framework | Credited as prior work; no novelty claimed for that identity |
| [Pons, Semple and Steel (2019)](https://doi.org/10.1007/s00285-018-1296-9), [author manuscript](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/pons.pdf) | Nonbinary definitions and proximity characterizations | Credited; isolated single-vertex convention handled separately |
| [Hayamizu (2021)](https://doi.org/10.1137/19M1297403), *A Structure Theorem for Rooted Binary Phylogenetic Networks and Its Implications for Tree-Based Networks* | Zig-zag structural and algorithmic results | Background; the new obstruction does not depend on this decomposition |
| [Suzuki, Guo and Hayamizu (2024)](https://doi.org/10.1109/TCBB.2024.3456575), [author institutional record](https://waseda.elsevierpure.com/en/publications/bridging-between-deviation-indices-for-non-tree-based-phylogeneti/) | Relationship between leaf addition and missing vertices in a covering subtree | Different measures; not an arc-addition resolution |
| [Suzuki and Hayamizu (2025)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.WABI.2025.19) | Minimum-tier and minimum-level support networks | Different optimization problem; not a resolution of Conjecture 6.6 |
| [Frohn and Suzuki (2026)](https://arxiv.org/abs/2610.23426), *The nearest neighbor interchange proximity measure for the tree-basedness of rooted binary phylogenetic networks* | The catalogue's recent related paper; primary arXiv retrieval failed, author text was available via a [paper mirror](https://www.paperpeel.com/paper/2610.23426) | Its reviewed measures concern rNNI, leaf addition, coverings and edge deletion; no arc-addition resolution was located |

The 2024 paper's full publisher text was not obtained; its author-supplied institutional
abstract was checked. The search result is therefore qualified by these access limits.

## Review and attribution

The proof was developed in this session. A separate agent reviewed the ordered-antichain
argument, all family degree and reachability conditions, the optimal augmentations,
the path-cover argument and the general construction. It found no mathematical gap.
The concrete Lean definitions were separately checked to model graph-level arborescences
and arbitrary legal operation sequences. The pinned build and runtime axiom audit cover the primary Lean proofs. The extension notes describe the remaining formal work.
