# Prior-work and novelty audit

Audit date: **29 November 2026**. This is a documented search, not an exhaustive novelty certificate.

## Repository exclusion check

The coordinating agent checked the default branch at `0960bcc7ac47dc7e28b8be676aaefecac5665507`, all 308 remote branches, and historical directory paths. No prior `grindstaff2019.*` or `valdezcabrera*` question directory was found. The all-state GitHub PR search `grindstaff OR valdezcabrera` returned no matching PRs. The current catalogue has no draft link for `grindstaff2019.2`.

The existing `lueg2024.*` directories concern a different, wald-space geometry and were excluded from the research lane. No catalogue or unrelated directory is changed by this package.

## Primary sources actually inspected

| Source | What was inspected | Consequence |
| --- | --- | --- |
| Grindstaff and Owen, [SIAM 2019 publisher record](https://doi.org/10.1137/18M1235855), and [arXiv:1807.04235v1 PDF](https://arxiv.org/pdf/1807.04235) | The complete accessible 27-page primary preprint, especially §§2–5 and §6 future work. The final publisher record confirms title/year/pages, but the final publisher PDF was not obtained. | The original extension/relaxation problem is genuine. Statements quoted by number in the correction discussion refer **only to the retrieved preprint**, where they are Proposition 5.5 and Lemma 5.6; the catalogue's final-paper numbering differs. |
| Zairis et al., [arXiv:1607.07503 PDF](https://arxiv.org/pdf/1607.07503) | §4.3, Lemma 4.6, Proposition 4.8, Remark 4.9, Theorem 4.10. | Ordinary pruning sums edge lengths. The source gives a depth-dependent expansion argument. It does **not** support attributing the separate logarithmic claim to Zairis et al. The sharp square-root bound is derived independently here. |
| Valdez Cabrera and Willis, [2025 full primary article](https://pmc.ncbi.nlm.nih.gov/articles/PMC12356048/) / [DOI](https://doi.org/10.1109/TCBBIO.2025.3526422) | Definitions 2.4–2.6, orthant search and mutually restricted extension spaces in §IV, and Discussion. | Already supplies an algorithm for two-extension-space BHV distances beyond original supporting-orthant restrictions. The paper also handles zero internal edges. We credit this; the current package makes **no first global distance algorithm claim**. It leaves other future tasks, including formal pruning of orthant candidates. |
| Valdez Cabrera and Willis, [2026 publisher record](https://doi.org/10.1016/j.aam.2026.103091) and [primary arXiv:2508.06747 PDF](https://arxiv.org/pdf/2508.06747) | Definitions 4–8 and the distinction between ordinary extension and sprouting spaces. | Towering space changes the merging rule to the `L²` norm and restricts leaf removals. Its nonexpansion results must not be substituted for ordinary sum-pruning. |

## Search coverage

Both search systems were used for:

- `"Representations of Partial Leaf Sets"`, the earlier title `"Geometric comparison of phylogenetic trees with different leaf sets"`, and the author/paper citation trail.
- `"BHV" "pruning" "Lipschitz"`, `"tree dimensionality reduction" "Lipschitz"`, `"tree dimensionality reduction" "sqrt"`, and `"extension spaces" "stability" phylogenetic`.
- Majority-orthant and unresolved-tree extensions, plus 2025/2026 extension-space and Towering-space follow-ups.

No inspected primary source states the exact universal `√(m+1)` factor for ordinary sum-pruning together with the literal retained-subcomplex isometry and all-orthant relaxation package. The mechanism—Cauchy–Schwarz on concatenation fibers—is elementary and is not claimed as a new general inequality. Published priority remains subject to specialist review.

## Why this question was selected

`grindstaff2019.2` is older than the 2025/2026 extension-space questions, admits an unrestricted all-taxa theorem, and permits exact source audit. Its main issue is global geometric control rather than a fixed-size numerical experiment.

- **Selected `.2`:** sharp unrestricted stability, an exact global relaxation, and a positive binary obstruction to an earlier local inclusion.
- **Deferred `.3`:** majority compatibility strongly overlaps classical maximum-compatible-tree/quartet formulations; a simple encoding or padding hardness consequence would not justify a new-result claim without a sharper contribution.
- **Deferred `.4`:** part of the nonbinary/two-space extension has already been addressed by the 2025 article. The present theorem includes unresolved trees but is packaged under `.2` only.
- **Deferred 2025/2026 mean/geodesic questions:** potentially valuable, but more recent and less directly closeable with a complete faithful formal draft in this round.

## Exact correction scope

The 2018 preprint invokes `log₂N` as an expansion factor in the discussion around Propositions 5.4–5.5. The 64-taxon exact family has expansion `√62>6`, which contradicts a universal factor of that form for Euclidean length-summing pruning.

Its Proposition 5.5 also states an **unscaled** neighborhood inclusion. The four-taxon example has source distance `√2/6<1/4`, projected error `1/3`, and target minimum edge one. It therefore violates that inclusion while satisfying the stated small-radius threshold. This is a stronger and smaller obstruction than the factor example.

These are findings about the retrieved preprint, not assertions that its final journal version is erroneous. No source authors were contacted.
