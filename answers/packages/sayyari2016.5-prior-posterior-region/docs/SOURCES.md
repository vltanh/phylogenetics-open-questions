# Selection and source record

Accessed 2026-11-29.

## Chosen theoretical question

`sayyari2016.5`, from `questions.tsv`, is theoretical further work: investigate the effect of the Yule parameter λ and alternative branch-length priors on local support. Its source is Sayyari and Mirarab (2016), Limitations and Future Work, pp. 1666–1667. Repository and PR-body screening by the coordinating agent found no earlier package explicitly addressing this question. Immediately before publication, the coordinating agent refreshed all 126 existing pull requests and found no selected-ID overlap; base main was `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

The result addresses the broad common-prior sensitivity class. The named one-parameter Yule trajectory and coupled priors remain open. The question must remain `partial`, not solved or fully claimed.

## Primary references

1. [Sayyari and Mirarab (2016)](https://doi.org/10.1093/molbev/msw079), *Fast Coalescent-Based Computation of Local Branch Support from Quartet Frequencies*. Equations (2)–(4) give the posterior integrals and local likelihood; (5) and Theorem 1 give the Yule specialization. The supplied likelihood is adopted literally. The common coefficient cancels from posterior ratios.
2. [Zhang and Mirarab (2022)](https://doi.org/10.1093/molbev/msac215), *Weighting by Gene Tree Uncertainty Improves Accuracy of Quartet-based Species Trees*. Its branch support calculation applies the same formula to weighted counts. Our real-count result concerns that formula and is not a new sampling-model calibration theorem.
3. [Winkler (1988)](https://doi.org/10.1287/moor.13.4.581), *Extreme Points of Moment Sets*. Finite-support moment geometry is classical. Our elementary two-moment construction is proved in full; no priority is claimed for the general moment principle.
4. [Stadler and Steel, author manuscript](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/tanja2011.pdf), *Distribution of branch lengths and phylogenetic diversity under homogeneous speciation models*. Background for the Yule rate `2λ`, as credited in the source. Not used in the new moment-region proof.

Targeted searches checked the original source, weighted ASTRAL, later local-posterior uses and prior-sensitivity references. They did not identify the explicit posterior-region characterization. This is a bounded novelty screen, not exhaustive bibliographic certification.

## Stopped route

`minh2020.1` asks whether missing data systematically depress gCF and sCF. The catalogue labels it **experimental**, whereas the present task requests theoretical questions, so it was screened and not developed. The 2020 paper and 2024 review also describe gCF conventions differently; no claim about their implementation was made.

## Remaining work

- Compile and replay the pinned Lean project, run the enforcing axiom audit and both Comparator kernels.
- Obtain independent mathematical and bibliographic review.
- Characterize the path within the attainable region traced by the Yule λ family.
- Extend to topology-dependent conditional branch priors and genuinely joint species-tree priors.
- Establish appropriate empirical or frequentist calibration under model error; no such guarantee is implied by prior attainability.
