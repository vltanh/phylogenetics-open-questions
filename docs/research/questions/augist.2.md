# Gene-topology likelihoods for AUGIST resampling

A Mesquite 4.03 criterion and tree-block filler score rooted genealogies by their coalescent topology probabilities. Each replicate keeps its sampled block fixed, multiplies locus probabilities at shared species parameters, profiles the finite panel and weights distinct winning topologies equally. Proportional likelihood vectors compute the exact replicate law for independent draws. For dependent draws with given marginals, the attainable support forms an interval with sharp triplet bounds.

This implements the likelihood criterion in the AUGIST workflow on a finite panel of rooted binary species models, with a single genealogy per locus and neutral coalescence without migration. Shared lengths are profiled on that panel. The numerical tie convention and the software are tested separately from the exact Lean model. The output describes resampling frequencies, which need not equal posterior probabilities.

[Paper](../../../answers/packages/augist.2-likelihood-resampling/docs/paper.pdf) · [Proof map](../../../answers/packages/augist.2-likelihood-resampling/docs/FORMALIZATION.md)
