# Source and selection audit

Reviewed 29 November 2026.

## Original question and primary source

- Catalogue ID: `zhang2010.1`, gene-tree / Ancestral state and sequence reconstruction, theoretical, 2010.
- Zhang, Shen, Yang and Li, *Analyzing the Fitch Method for Reconstructing Ancestral States on Ultrametric Phylogenetic Trees*, Bulletin of Mathematical Biology 72 (2010), 1760–1782.
- DOI: https://doi.org/10.1007/s11538-010-9505-8
- Author-uploaded primary-paper PDF: https://www.researchgate.net/profile/Guoliang-Li-2/publication/41089745_Analyzing_the_Fitch_Method_for_Reconstructing_Ancestral_States_on_Ultrametric_Phylogenetic_Trees/links/0912f50ad69fc42c0c000000/Analyzing-the-Fitch-Method-for-Reconstructing-Ancestral-States-on-Ultrametric-Phylogenetic-Trees.pdf
- Original Section 5 was read through the author-uploaded full text, including Eq. (15)–(22), the definition/figure of the Hennigian comb, and the final star-like paragraph. The source uses `λ` equal to twice the substitution rate and `n+1` leaves for `n` internal levels. Tie breaking is uniform only at the final root Fitch set.

## Existing results credited

The source already gives the two-state set-probability recurrences, the exact general-comb two-step recurrence, and a parity-dependent product expansion. The closed contracted-comb expression is their explicit geometric specialization; this work does not label the recurrence or generic dynamic programming as new. The source's star-like paragraph leaves leaf number and the order/joint nature of the limiting parameters implicit. The draft supplies exact errors, the precise two-scale criterion, sharp timing equality cases and a complete temporal-comb saturation characterization.

## Novelty screening

Searches used the exact title, the original author names, and combinations of “Fitch”, “comb”, “star-like”, “4/3”, “conjecture”, “reconstruction accuracy”. Primary-source hits located the original assertion and related later work; no later proof of this exact joint-limit statement was identified. This is a targeted screen, not exhaustive priority certification. The paper expressly acknowledges this limit.

Repository base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`. The main catalogue had no draft for this exact question. The coordinating agent checked repository/PR history and reported no earlier attempt on `zhang2010.1`. Previously worked Herbst/Li accuracy/support and `roch2021.1` questions were excluded. No global catalogue entry is silently marked solved by this directory.

## Rejected or narrowed interpretations

- Fixed leaf number alone does not have the coefficient 4/3; its exact smaller coefficient is recorded.
- A hard polytomy uses a different parsimony estimator. A three-leaf majority computation and a four-leaf balanced binary computation show strict differences from the comb.
- “All star-like trees” without a specified resolution is not a theorem here.
- Arbitrary-tree convergence (`zhang2010.2`) is outside this result and remains open here.
- Zero total correlation supports a continuous normalized gain, but division by zero is never used for an actual ratio.

## Next work

Run the supplied pinned Lean build and Comparator/NanoDa checks; resolve any elaboration errors. Obtain independent human mathematical review and a broader priority search before publication. No additional mathematical lemma is left assumed in the finite comb factorization or epsilon saturation proof.
