# Research and prior-work audit

Audit date: 2026-11-29. Catalogue snapshot: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Question and selection

`spin.3`, Kedzierska et al. (2012), asks to expand SPIn to Algebraic Time Reversible, Stable Base Distribution and covarion models (Discussion, p. 936). The selected tractable parts are complete SBD-star and at-least-three-state ATR-tree linear-constraint characterizations. It settles an entire family for arbitrary finite state and leaf counts, rather than producing a bounded example or assuming the desired tensor span. The original multi-model extension remains Partial.

Original paper: A. M. Kedzierska, M. Drton, R. Guigó and M. Casanellas, *SPIn: Model Selection for Phylogenetic Mixtures via Linear Invariants*, MBE 29 (2012), 929–937, [DOI](https://doi.org/10.1093/molbev/msr259), [publisher PDF](https://academic.oup.com/mbe/article-pdf/29/3/929/13645541/msr259.pdf). SPIn's object is model selection under mixed evolutionary processes, not a promise of unique tree reconstruction from the resulting constraints.

## Repository audit

The team inspected the current catalogue and repository directories and searched an all-state collection of **286 pull requests**, including open and closed/merged entries. Searches included exact question identifiers and broader terms: `spin`, `SBD`, `stable base`, `stationary`, `ATR`, `covarion`, `mixture`, `equivariant`, and the relevant author names. No previous approach to `spin.3` or the general all-state SBD completeness statement was found. This is a dated search result, not a guarantee concerning later or private work.

Two nearby efforts were inspected rather than ignored:

- [PR #227](https://github.com/vltanh/phylogenetics-open-questions/pull/227): `casanellas2012.1`, equivariant/Young-type mixture-span work. The general SBD family here is not assumed equivariant under a fixed state-permutation group.
- [PR #27](https://github.com/vltanh/phylogenetics-open-questions/pull/27): equal-input mixtures, especially `n = κ + 1`. Equal-input edge kernels form a restricted subset of stationary kernels. Its binary prior-work credit identifies Matsen–Mossel–Steel (2008), which is credited in this package. No correction to that PR's target is claimed.

The wider family audit found `jaffe2020.1` previously approached; it was excluded. The actual submission modifies only the `spin.3` question directory.

## Literature findings and their effect on the claim

| Primary source | What it establishes or addresses | Effect on this result |
|---|---|---|
| Allman–Rhodes, *Phylogenetic invariants for stationary base composition*, JSC 41 (2006), 138–150; [2004 preprint](https://arxiv.org/abs/q-bio/0407035) | Defines SBD, SD and ATR; derives necessary singleton-marginal equalities and other model invariants | The marginal equations are credited; their complete all-order SBD span is the target here |
| Matsen–Mossel–Steel, *Mixed-up Trees: the Structure of Phylogenetic Mixtures*, BMB 70 (2008), 1115–1139; [DOI](https://doi.org/10.1007/s11538-007-9293-y), [author PDF](https://matsen.fredhutch.org/papers/matsen2008mixed.pdf) | Propositions 14–15 address the uniform and nonuniform binary mixture spaces | Both binary regimes are known; their inclusion is completeness/verification work, not novelty |
| Casanellas–Fernández-Sánchez–Kedzierska, *The space of phylogenetic mixtures for equivariant models*, AMB 7 (2012), 33; [full paper](https://link.springer.com/article/10.1186/1748-7188-7-33), [preprint](https://arxiv.org/abs/1110.0920) | Theorem 17 treats JC69, K80, K81, SSM and GM. The preprint mentions π-SBD in Example 2.7 | Merely defining π-SBD there does not provide the all-state SBD completeness statement; this distinction was checked against the final theorem |
| Casanellas–Steel, *Phylogenetic mixtures and linear invariants for equal input models*, JMB 74 (2017), 1107–1138; [DOI](https://doi.org/10.1007/s00285-016-1055-8), [author PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/mixtures.pdf) | Equal-input mixture spaces with fixed stationary distribution | The narrower kernel family does not imply general SBD completeness; the existing repository question is not repeated |
| Casanellas–Homs–Torres, *A Novel Algebraic Approach to Time-Reversible Evolutionary Models*, SIAM J. Appl. Math. 84 (2024), 1845–1867; [DOI](https://doi.org/10.1137/23M1605302), [author PDF](https://mat.upc.edu/en/people/marta.casanellas/23m1605302-1.pdf) | Simultaneous eigenbasis framework for ATR; explicit TN93 invariants | ATR requires commutation. Arbitrary stationary perturbations cannot be passed off as an ATR solution |
| Casanellas et al., *Computing phylogenetic invariants for time-reversible models: from TN93 to its submodels*; [arXiv](https://arxiv.org/abs/2505.20526), [DOI](https://doi.org/10.1016/j.jsc.2026.102610), online 2026 / JSC 139 (2027), 102610 | Recent time-reversible TN93, F81 and F84 developments | Keeps the literature audit current; these restrictions differ from general SBD |

Searches combined the original title and citation chain with `stable base distribution linear span mixtures`, `SBD phylogenetic linear invariants`, `stationary Markov tensor mixtures`, and later ATR/TN93/F81/F84 work. The original definitions and the closest completeness claims were examined, not just titles or abstracts. Follow-up searches added `algebraic time reversible mixture linear span`, `ATR linear invariants pairwise symmetry`, `GTR mixtures linear invariants`, and classical linear-invariant citation chains. No matching general all-state SBD/ATR completeness theorem was located in this audit; see the separately dated ATR literature addendum for the final citation-chain check. Priority therefore remains a **proposed contribution**, subject to independent expert/literature review; absence from this search is not proof of novelty.

## Exact contribution boundary

The proof works with actual positive stationary star kernels and all real tensors. It characterizes their linear span and finite signed affine hull, proves the exceptional binary case, and allows composition to vary across components. The two unconditional algebraic identities are a full product expansion and an alternating finite difference. Positivity and stationarity are proved for the explicit witnesses. No completeness assumption is placed in the model definition.

For a DNA SBD model, the resulting complete linear rules are the singleton marginal constraints. This is useful as the algebraic input to a SPIn extension and as an obstruction to searching for additional higher-order linear rules. It is not a characterization of convex-mixture membership or a calibrated statistical selection algorithm. The extension now treats commutation explicitly: an exact weighted Householder basis with every cubic moment nonzero, positive commuting spectral kernels, actual binary-comb contractions and pair-square polarization prove the ATR characterization. Necessary singleton and pair symmetry conditions were already known; their sufficiency for all-state mixture spans is the proposed contribution. Both SBD and ATR spans are proved unchanged by requiring every edge determinant to be nonzero. Hidden covarion states and statistical calibration remain outside the formal results.

## ATR extension and covarion boundary

The expanded paper characterizes all nonsingular ATR tree mixtures for positive composition and at least three states. The proof uses all labelled binary trees; it does not identify the span with that of a star. This distinction matters because a star can have additional higher-moment restrictions. Every lower generator comes from a finite combination of positive commuting tree laws, and every necessary marginal identity is derived from the actual finite tree likelihood.

The accompanying `COVARION_RESEARCH.md` distinguishes stationary homogeneous sCov/eCov/Cov from nonstationary variants in the original citation chain. It records a promising mathematical GTR/random-clock bridge and the formal obligations still missing. Those bridges are not numbered paper results, not comparator targets and not grounds to mark the full question solved. The exact covarion and classical ATR literature addenda preserve their primary source URLs.

## Abandoned lead: `eriksson2005.1`

This candidate was audited first and not packaged as a new result. Eriksson's [*Tree Construction Using Singular Value Decomposition*](https://www.nickeriksson.com/pdf/treeSVD.pdf), [DOI](https://doi.org/10.1017/CBO9780511610684.023), asks whether almost-splits from Theorem 19.5 can improve reconstruction. The printed rank expression in that theorem is incorrect, but the correction is already known:

- Snyman–Fox–Bryant (2023), [*Parsimony and the rank of a flattening matrix*](https://pmc.ncbi.nlm.nih.gov/articles/PMC9911492/), [DOI](https://doi.org/10.1007/s00285-023-01875-y), proves the minimum-vertex-separator rank characterization under its stated assumptions and connects binary-tree rank/parsimony with distance to displaying a split.
- Casanellas–Fernández-Sánchez (2011), *Relevant phylogenetic invariants of evolutionary models*, Proposition 3.1/Remark 3.3, already provides the generic binary-tree rank statement. [DOI](https://doi.org/10.1016/j.matpur.2010.11.002).
- Sumner's subflattening work and Stevenson–Holland–Charleston–Sumner (2023), [*Evaluation of the Relative Performance of the Subflattenings Method for Phylogenetic Inference*](https://pmc.ncbi.nlm.nih.gov/articles/PMC9886601/), [DOI](https://doi.org/10.1007/s11538-023-01120-z), address dimension reduction and observed performance. [Split Scores](https://academic.oup.com/sysbio/article/66/4/620/2684527) also addresses SVD-based split assessment.

A new, justified improvement of the almost-split algorithm was not established. Recording these known corrections and moving to the complete SBD characterization follows the throughput priority without relabeling literature results as new.
