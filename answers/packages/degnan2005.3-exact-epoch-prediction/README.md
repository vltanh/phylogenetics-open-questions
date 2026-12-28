# Exact Bayesian gene-tree prediction with exponential species epochs

Degnan and Salter's Bayesian extension asks for unconditional gene-tree probabilities, expected differences between random gene trees, and posterior species-tree estimates and credible sets. BEST and *BEAST supply published Bayesian inference for the latter. The research draft derives exact prior and posterior predictions from observed gene topologies under a finite mixture of ranked species histories with independent exponential interspeciation durations.

The epoch algorithm retains the joint forest across loci. A single epoch cutoff races all coalescence events, including incompatible ones whose probability is discarded. Starting from singleton leaves, the algorithm returns the joint probability of the specified unranked gene topologies. It gives exact component and topology posteriors and shared-history posterior predictive probabilities. The method assumes unlinked loci and one allele per species per locus. It can require exponentially many states and does not integrate raw sequence likelihoods. Population and locus pair rates are fixed within an epoch.

For two loci with the same conditional topology law, for both topology and rooted-triplet mismatch, the excess expected disagreement under independently drawn species histories is a sum of variances. An exchangeable ranked prior yields a three-state recursion for expected triplet disagreement in linear arithmetic time. The three-species example gives disagreement probabilities of 4/9 with shared species history and 2/3 with independent histories.

- [Draft paper in PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Verified Lean targets and proof scope](LEAN.md)
- [Standalone Palomar source archive](palomar-source.zip) and [SHA-256 checksum](palomar-source.zip.sha256)

Run the rational reference checks with `python3 checks/verify.py`. The script checks the joint epochs, root completion, killed mass, unequal locus rates, posterior probabilities and triplet prediction. The small full-likelihood examples use fixed per-locus rates, and the epoch function accepts individual population and locus rates. The triplet calculation is checked against exhaustive ranked-history sums through six species.

James H. Degnan and Laura A. Salter proposed the question. The-Anh Vu-Le directed the research with OpenAI Codex assistance. A separate Codex agent independently reviewed the mathematical arguments.
