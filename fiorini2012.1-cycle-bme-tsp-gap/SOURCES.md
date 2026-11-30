# Source, priority, and repository audit

Audit date: 29 November 2026 (America/Chicago).

## Original question

- **ID:** `fiorini2012.1`.
- **Paper:** Samuel Fiorini and Gwenaël Joret, *Approximating the Balanced Minimum Evolution Problem*, Operations Research Letters 40 (2012), 31–35, [DOI](https://doi.org/10.1016/j.orl.2011.10.003).
- **Author preprint read directly:** [arXiv:1104.1080](https://arxiv.org/abs/1104.1080), v1, §4.3, **Conjecture 4.3**. The catalogue cites **Conjecture 4.4** in the journal, p. 35. These refer to the same cycle-metric limit.
- The article explicitly distinguishes the conjectured TSP gap from its already-proved MST gap. This package does not mislabel the latter as new.
- The objective in this package follows their twice-Pauplin normalization. Mixing this with ordinary Pauplin length would change the ratio by two.

## Repository screening

Root audited the main tree at commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`, all 286 PRs then available, and remote branches before selecting the question. An exact-ID search returned no prior `fiorini2012.1` work. A later exact question/branch search also returned none. Topic searches included cycle metrics, BME/TSP gaps, and Fiorini–Joret. Existing work on bounded-rate rooting, SBiX cycles, NJ error propagation and LogDet bounds was excluded from selection.

The root's full screening record is available in this session's research audit. This directory contains only this question's work; catalogue changes are deliberately outside the PR's scope.

## Literature inspected

1. **Fiorini–Joret 2011/2012**, as above: original question, normalization, MST upper construction and TSP lower bound.
2. **Leonid Chindelevitch, Matthew Penn, Samir Bhatt**, *A Compact Weight-Space Integer Programming Formulation for Balanced Minimum Evolution*, [arXiv:2610.23947v1](https://arxiv.org/abs/2610.23947), dated 8 October 2026. Read the cut-spectrum statements and Appendix B in full. Their normalization is `W = w/2`. The path boundary characterization and cut formula are credited background. The paper does not state the cycle-metric TSP-limit result or the incompatible-family deficit bound proved here.
3. **Daniele Catanzaro, Martin Frohn, Olivier Gascuel, Raffaele Pesenti**, *A tutorial on the balanced minimum evolution problem*, EJOR 300 (2022), 1–19, [DOI](https://doi.org/10.1016/j.ejor.2021.08.004). Inspected the approximation discussion. Its discussion does not supply the present cycle-limit proof.
4. **Daniele Catanzaro, Raffaele Pesenti, Francesco Pisanu**, *A note on the approximability of the balanced minimum evolution problem*, ORL 67 (2026), 107438, [DOI](https://doi.org/10.1016/j.orl.2026.107438), [author manuscript](https://francescopisanu91.github.io/publications/approximability_BMEP.pdf). Inspected the bounds and approximation results; searched full text for cycle/conjecture. Its bounded-positive-distance results do not answer this asymptotic cycle question.
5. **Catanzaro–Pesenti–Wolsey 2020**, *On the Balanced Minimum Evolution Polytope*. Searched the available author-hosted full text for cycle, Fiorini, and Joret, and checked the related discussion in the 2026 cut-spectrum paper. No cycle-limit resolution was located.
6. **Charles Semple and Mike Steel**, *Cyclic permutations and evolutionary trees*, Advances in Applied Mathematics 32 (2004), 669–680: standard circular-order interpretation and objective background.

## Search strings

Both available search engines were used. Queries included:

- `Fiorini Joret Approximating the Balanced Minimum Evolution Problem cycle conjecture`
- `balanced minimum evolution Conjecture 4.4`
- `balanced minimum evolution cycle metric`
- `balanced minimum evolution shortest path conjecture`
- `Fiorini Joret conjecture minimum evolution`
- `balanced minimum evolution Kalmanson optimal`
- `A note on the approximability of the balanced minimum evolution problem`

No prior resolution of the original conjecture was located. Search coverage and source availability cannot guarantee historical priority. The recently published cut classification is an essential credited ingredient; novelty is claimed only for the new packing argument and its consequences.

## Attempts and remaining problems

Exact enumeration through nine leaves suggested cyclic caterpillars are optimal. Proving that stronger statement would require a separate optimizer characterization; it was not needed to settle the authors' asymptotic question. A direct pointwise row/Kraft argument was too weak because it ignores compatibility between rows. The successful route packs cut deficits at a shared boundary vertex.

Remaining: exact finite-`n` optimum, all cycle-optimal topologies, sharp constants in the incompatible-family deficit bound, and the literal-graph completion of the formalization. These do not affect the mathematical limit claimed in the paper.
