# Selection and prior-work audit

Audit date: 29 November 2026 (session calendar). Base: `0960bcc`.

The catalogue question `nye2011.4` asks for population-genetic distributions in tree-space geometry and sampling theory of principal lines. It is the oldest untouched theoretical PCA question selected after the earlier PCA round.

- Exact all-state GitHub PR search for `nye2011.4`: no result.
- All 308 fetched remote-reference trees were scanned for this question and coalescent/PCA filenames: no earlier package. Main was included. Broader all-state PR searches for coalescent/principal and principal/sampling found unrelated coalescent inference and tropical-PCA work.
- Existing PR373 (`nye2017.5`) supplies deterministic spider optimizer algebra. This package credits that work and targets a new distributional question; the top-two-score rule is not a new contribution here.
- Existing Takazawa–Sei density work and PR427 concern density estimation/bending, not principal-line sampling.
- Primary literature reviewed: Nye (2011), Takazawa–Sei (2024), Degnan et al. (2009), Benner et al. (2014), Fang–Santos (2019/preprint). The MSC density, majority-consensus threshold, conditional-mean consensus concerns, and generic nonsmooth bootstrap failure are already established and are credited.

Searches included `coalescent principal geodesic asymptotic`, `coalescent principal lines`, `tree space principal sampling distribution`, `Takazawa Sei coalescent moment`, and `phylogenetic principal folded normal`; no prior explicit sampling law or propagated consensus-threshold law for Nye's projected-variance statistic was found. This is a bounded audit, not an exhaustive priority certification.
