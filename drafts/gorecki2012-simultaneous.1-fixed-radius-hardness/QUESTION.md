# Question selection and status

**Result status: Claimed.** Proposed mathematical resolution in the original multicopy model; kernel-checked, with specialist human review pending.

## Original question

- Catalogue ID: `gorecki2012-simultaneous.1`.
- Hub/family: species-tree; duplication, loss, transfer and paralogy.
- Authors/year: Paweł Górecki and Oliver Eulenstein, 2012.
- Source: [Algorithms: simultaneous error-correction and rooting for gene tree reconciliation and the gene duplication problem](https://doi.org/10.1186/1471-2105-13-S10-S14), BMC Bioinformatics 13(Suppl 10), S14.
- Source locations: Problem 2 (`k`NNIST), weak-edge variants, and conclusion, page 8.
- Intended question: establish intrinsic computational hardness of species inference when unrooted gene trees may first be corrected and optimally rooted.

The original objective is a positive weighted sum of LCA duplications and losses. The principal result fixes both weights to one, a permitted original-model setting. The model allows repeated species labels and missing taxa, with full-species-tree path lengths for losses. The radius counts edits to gene trees; the species tree itself is optimized globally.

## Why this question was selected

It is a longstanding theoretical question with an attainable exact reduction and a high-impact outcome: NP-completeness for every fixed positive radius, exact score decoding and optimizer preservation. The new proof also supplies a reduction for radius zero, addressing the broader unrooted-complexity direction still identified in the 2020 primary literature.

The original investigation screened the then-visible PR records. The integration review on 2026-11-30 checked the current catalogue and canonical packages again; this is the only draft attached to this catalogue ID, and no duplicate fixed-radius amplification answer was found. Previously attempted questions about fixed-species reconciliation, species-NNI local search, leaf-removal correction or other GDL objectives were excluded as separate problems.

## Literature screen

The original 2012 article's full definitions and open-problem statement were read. [Górecki–Markin–Eulenstein (2020)](https://doi.org/10.1186/s12862-020-01700-w), *Exact median-tree inference for unrooted reconciliation costs*, explicitly distinguishes known rooted hardness from then-open unrooted complexity. Its general optimal-root plateau theory is credited; no novelty is claimed for that theory.

The source hardness is [Ma–Li–Zhang (2000)](https://doi.org/10.1137/S0097539798343362), *From Gene Trees to Species Trees*. The publisher abstract confirms duplication/mutation-cost hardness; the 2012 and 2020 primary papers identify it as the rooted reconciliation hardness source. The full 2000 proof was not accessible in this bounded search and is treated as published background, not a newly audited proof.

The integration review re-read the cached original publisher PDF (SHA-256 `9690b903216e2ebb92a8edbf92e51642f34b53bb1f98d875a3a2bb35dad25e38`). Problem 2 on page 6 optimizes the species tree after per-gene NNI corrections and free edge rooting; the conclusion on page 8 identifies the conjectured hardness. Both positive original weights may be set to one. The weak-edge model permits all internal edges to be eligible.

Targeted searches refreshed on 2026-11-30 included `kNNIST hardness`, error-corrected gene duplication NP-completeness, unrooted duplication–loss species-tree hardness, and NNI correction complexity. No later fixed-positive-radius resolution was found. This is a bounded priority screen, not a guarantee of novelty or an author endorsement.

## What is established and what remains

Claimed: fixed-radius NP-completeness under unit DL cost; paper-level pure-duplication consequence; para-NP-hardness in radius; exact threshold, ceiling-decoder and optimizer transfer; preservation of the species set; robustness to bounded correction policies containing the unchanged tree.

Not settled here: singly labelled input restrictions, approximation quality, useful combined parameters, or practical algorithms for constrained data. The pinned build, all seventeen target axiom audits, an exhaustive 367-declaration audit, and independent Comparator checks with Lean and NanoDa kernels pass. Specialist human review remains pending. These limitations do not change the scope of the claimed answer to the original multicopy hardness question.
