# Prior-work and selection audit

Initial audit 2026-11-29. Verification updated 2026-11-30. Base repository inspected: `vltanh/phylogenetics-open-questions`, main commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Question and priority

`coronado2020.1` asks for the minimum-Colless shapes having the fewest automorphisms, or a formula for the least number. It is a precise 2020 question with a practical all-size optimization target. The original 62-page author preprint was read, especially the root-split characterization, the symmetry discussion, and Section 5's explicit open question and 24-leaf example.

- Primary paper: https://doi.org/10.1007/s00285-020-01488-9
- Author preprint: https://arxiv.org/pdf/1907.05064 (v2, 17 February 2020).
- Author-maintained Colless fact sheet: https://treebalance.wordpress.com/colless-index/

## Repository exclusions

The parent task audited the main catalogue, root directories, remote branches, and all-state PRs. Exact all-state PR queries for `"coronado2020.1"` and `"coronado2020.3"` returned no results before work. The 30 November exact-ID PR search returned only #329. Broader queries included `"Colless"`, `"symmetry"`, `"automorphisms"`, and `"fischer2023-balance"`.

Prior work inspected and credited:

- `fischer2023-balance.21-colless-minimizer-count`: counts all minimizing shapes, including dyadic-offset polynomial formulas and a mirror bijection. Its README, `SlotCounts.lean`, `SlotLaw.lean`, and `colless_counts.py` were read. Its split generator is translated and explicitly credited in the present implementation; the current result is a symmetry refinement and optimizer, not a rediscovery of total counts.
- `.11` symmetry/Rogers spectra, `.22/.23` Colless moments, `.38` rooted quartet extrema, and `.48` maximum width are already repository work and were excluded.
- PR 29 concerns the natural/rational Colless-like obstruction (`mir2018.2`), and PR 50 treats B2 variance (`fischer2023-balance.20`); neither is the current question.

A separate AI research site, https://lean.up.railway.app/, advertises labelled minimal-Colless counting (`coronado2020.3`). That unreviewed claim is not treated as established literature. It makes `.3` an unattractive novelty target, so `.3` was not pursued or packaged.

## Literature search

Searches included:

- `"minimal Colless" "automorphisms"`
- `"Colless" "least" "symmetry"`
- `"minimum Colless" "symmetry vertices"`
- `"Colless" "minimum" "automorphisms"`
- `"Colless" "symmetry" "24"`
- `"minimum Colless" "symmetry" 2026 2025 2024`

Primary results were the 2020 source, the author-maintained fact sheet, the 2023 survey, the 2025 GFB paper, and Knüver–Fischer's 2026 work on building blocks. The source's maximum-symmetry GFB result and existing minimum-Colless tree counts are credited, not claimed here. No located primary result supplies the three-representative compression, minimum-symmetry inventory refinement, or exact three-optimizer ray proved here. This is a documented search outcome, not a guarantee of historical priority.

Kalle Leppälä studies the dimension of the ultrametric exchangeable site-pattern model. Section 3 of the accessible author preprint summarizes the known minimum-Colless splits and tabulates automorphism counts for all rooted binary shapes with four through eight leaves. The stated extremal theorems concern the site-pattern model. The preprint contains no all-size least-symmetry characterization within the minimum-Colless class. [Author preprint, §3](https://arxiv.org/html/2610.27151v1#S3)

## What was established

1. The exact extra root-symmetry correction and all equality cases.
2. A three-representative exchange lemma, including collisions of an inserted child with a retained child.
3. A complete all-size optimizer and recursive equality characterization.
4. The whole symmetry generating polynomial, with nonnegative integer coefficient implementation.
5. The closed family `n=48*2^r`: minimum `29*2^r`, exactly three optimizers, and exponential separation in automorphism order from the maximally balanced tree.

## Routes and limits

A naive one-representative recurrence fails to retain necessary alternatives. Two representatives also fail: at 192 leaves they return symmetry 117 instead of 116. Three suffice uniformly by the proved exchange argument. For arbitrary leaf counts the formula is recursive. The elementary closed formula applies to `48*2^r`. Further extensions to other recursively constrained tree families are not part of this PR.
