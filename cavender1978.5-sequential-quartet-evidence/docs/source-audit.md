# Source and prior-work audit

Audit date: 2026-11-29. Question: `cavender1978.5`, evolutionary models and model selection, gene-tree estimation.

## Repository exclusion check

The question has no existing directory and no listed draft in the checked main checkout. The 100 most recent PR records (through #104) were inspected by the parent task. The earlier evolutionary-model PR #11 covers Neyman pairwise sufficiency, fixed-TN93 underestimation, and PoMo Lie structure; none is repeated here. The broader first batch's likelihood and gene-tree papers were also excluded.

## Primary sources checked

1. Cavender (1978), *Taxonomy with confidence*, Mathematical Biosciences 40, 271–280. DOI: https://doi.org/10.1016/0025-5564(78)90089-5 . Publisher abstract confirms the four-species confidence problem. The publisher blocked access to the full text; the sequential-sampling request on p. 277 is taken from the supplied `questions.tsv`, not represented as an independently inspected quotation.
2. Cavender and Felsenstein (1987), *Invariants of phylogenies in a simple case with discrete states*, Journal of Classification 4, 57–71. DOI: https://doi.org/10.1007/BF01890075 . The classical invariant framework is credited. The author-maintained PHYLIP documentation below was read for the exact statistical context.
3. Felsenstein, PHYLIP DNAINVAR documentation, https://csbf.stanford.edu/phylip/dnainvar.html . Explains the classical K/L invariants, fixed-sample contingency-table tests, and the multiple-comparison issue. Our underlying quadratic relation is not claimed new.
4. Ramdas, Grünwald, Vovk and Shafer (2023), *Game-theoretic statistics and safe anytime-valid inference*, https://arxiv.org/abs/2210.01948 . Nonnegative martingale evidence, optional stopping, and mixtures are background, not new claims.
5. Waudby-Smith and Ramdas (2024), *Estimating means of bounded random variables by betting*, https://doi.org/10.1093/jrsssb/qkad009 . General bounded-mean betting and confidence sequences are credited.
6. Steel's 1989 thesis, https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/msteel_thesis.pdf . The confidence-interval discussion was screened; its displayed index and searchable text concern fixed-sequence-length confidence sets, not the exact paired-observation evidence cone studied here.

Searches included the question title, Cavender + sequential sampling, phylogenetic confidence sequences, phylogenetic test martingales, quartet e-values, and anytime-valid phylogenetic inference. No exact prior source for the triangle/factor/oracle classification was found. This is a bounded search, not certification of historical priority. Further independent novelty review remains necessary.

## Proposed new claim versus background

The proposed contribution is the exact convex hull of the three-outcome paired-site CFN law, the complete polytope of valid one-step factors, its upper face, and the sharp activity-dependent expected-log optimum. The finite-path validity proof applies established sequential principles to this exact class. It is not a new quartet invariant, a new general maximal inequality, or a general solution to all evolutionary-model inference.
