# Literature audit and novelty boundary

Audit performed 29 November 2026 (America/Chicago). The selected catalogue row is preserved verbatim in `docs/source-question.json`.

## Question and existing answer

`bienvenu2022.1` asks to enumerate tree-child networks and sample them uniformly. It is explicitly tagged **theoretical**, in **Network structure and enumeration**. Bienvenu, Lambert and Steel restate earlier enumeration/sampling questions in the introduction of [*Combinatorial and stochastic properties of ranked tree-child networks*](https://doi.org/10.1002/rsa.21048), Random Structures & Algorithms 60 (2022), 653–689. Their paper's exact sampler concerns ranked networks, whose rankings change the distribution on unranked topologies. An [author PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/RSA.pdf) and [arXiv version](https://arxiv.org/abs/2007.09701) were inspected.

**The enumeration part already has a published answer.** Chang, Fuchs, Liu, Wallner and Yu, [*Enumerative and distributional results for d-combining tree-child networks*](https://doi.org/10.1016/j.aam.2024.102704), Advances in Applied Mathematics 157 (2024), 102704, give the exact ingredients used here:

- Definition 3.1 gives the prefix-constrained word class.
- Theorem 3.4 proves the word/permutation and decorated-network correspondence, hence `T(n,k) = n! c(n−1,k) / 2^(n−k−1)`.
- Lemma 3.6 identifies the terminal word segment; Proposition 3.7 gives the positive suffix recurrence.

The [full author HTML](https://arxiv.org/html/2209.03850v2), in particular Section 3.1 and Appendix A, and the [PDF](https://arxiv.org/pdf/2209.03850) were read. Those counting and bijection results are credited throughout this package, and are not claimed as new.

Their ingredients, combined with standard recursive generation, already imply the existence of a polynomial exact sampler. The method of ranking finite sums and products is classical; see Flajolet, Zimmermann and Van Cutsem, [*A calculus for the random generation of labelled combinatorial structures*](https://doi.org/10.1016/0304-3975(94)90226-7), Theoretical Computer Science 132 (1994), 1–35. This submission should be read as an explicit constructive and implementation completion of the sampling request, not a claim that its existence was mathematically inaccessible after 2024.

## Other relevant work checked

| Source | What it supplies and relation to this submission |
|---|---|
| Cardona, Ribas and Pons, [*Generation of Orchard and Tree-Child Networks*](https://doi.org/10.1007/s11538-023-01239-z), Bull. Math. Biol. 86 (2024), 10; [author preprint](https://arxiv.org/abs/2307.16252) | Injective exhaustive generation through minimum reduction sequences, with a C implementation. Exhaustively listing a class permits uniform selection, but is different in cost from the polynomial preprocessing and per-sample algorithm here. No claim is made that exhaustive generation was unavailable. |
| Lin, Liu, Liu, Liu and Xin, [*Proof of a Conjecture on Young Tableaux with Walls*](https://arxiv.org/abs/2601.09551), v3, September 2026 | The primary arXiv abstract states a proof of the Fuchs–Yu conjecture and, with Chang et al., the Pons–Batle counting conjecture. This is further enumeration progress, not used as a new result here. |
| Yu and Zhang, [*A Short Combinatorial Proof of the Pons-Batle Identity for Counting Tree-Child Networks*](https://arxiv.org/abs/2609.04979), September 2026 | Another proof of the two-parameter binary counting identity. Primary indexed abstract inspected; direct full-text access was unavailable during this audit. The present sampler uses the positive word recurrence, avoiding any need to invent graph insertion probabilities from the scalar identity. |
| Batle, [*Exact Enumeration of Phylogenetic Networks: The Tree-Child, Reticulation-Visible and Orchard Hierarchy*](https://arxiv.org/abs/2606.24325), 2026 | Primary indexed abstract and metadata inspected; direct full-text access was unavailable. It concerns exact enumeration and asymptotics. Searches for its title with “sampling” and “uniform” did not locate a competing explicit sampler; this is a documented search limit, not a proof of absence. |
| Pons Viver, [*Counting tree-child and reticulation visible networks*](https://arxiv.org/abs/2611.32460), submitted 24 November 2026 | Recent asymptotic-enumeration preprint found during the broader audit; relevant to the Airy-constant question `fuchs2021.1` and total enumeration. It is not needed for this exact sampler and is not represented as a new result of this package. |

The recent preprints are credited as preprints; no endorsement or peer-review status is inferred.

## Search scope

Both available web search indexes were used, supplemented by the primary sources above. Queries included:

```text
"tree-child networks" "uniform sampler"
"tree-child networks" "uniform random generation" words
"tree-child" "sampling" "Chang" "2025"
"uniform" "unranked tree-child" sampler
"tree-child networks" "sampler" -ranked -metropolis
"Generation of Orchard and Tree-Child Networks" "uniform"
"Exact Enumeration of Phylogenetic Networks" "sampling"
"2606.24325" "uniform"
"A Short Combinatorial Proof of the Pons-Batle" sampling
```

No separate prior implementation or paper with this exact uniform word-unranking sampler was found. That wording deliberately does not assert global novelty: the general sampling principle is already implicit in the published encoding, and inaccessible or unindexed work may exist.

## Repository exclusion check

The complete repository/PR/branch search is recorded in `SELECTION.md`. No previous approach to `bienvenu2022.1` was found. The nearby main packages `bienvenu2022.2-tree-child-ranking-counts` and `bienvenu2022.3-ancestral-lineage-limit` were explicitly read: they treat fixed-network ranking counts and ranked-network ancestral laws, respectively, and do not supply this unranked sampler. Broad PR-body searches for sampling with tree-child terminology also returned no relevant overlap. No existing directory or catalogue row is modified.

## What this package adds, and what it does not

It supplies complete word ranking/unranking, a direct DAG decoder and path-cover inverse, exact bounded-integer sampling, fixed- and variable-reticulation laws, rational activities, explicit operation/bit bounds and exhaustive independent small-case checks. It covers every `0 ≤ k ≤ n−1` and every reticulation indegree `d ≥ 2`, with the stated quadratic/cubic arithmetic bounds for fixed `d`.

It does not claim a new enumeration identity, a new word/decorated-network bijection, the first implication of sampler existence, or complete Lean verification of graph programs. These boundaries must remain visible in any PR or submission description.
