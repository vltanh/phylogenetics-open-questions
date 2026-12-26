# Source and novelty audit

## Exact catalogue question

`muscle5.2`, Edgar (2022), heuristic alignment, theoretical further work: add convergence criteria for diversified ensembles once sufficient diversity has been sampled. The catalogue points to Methods, “Diversified ensemble,” and records the median-column cap and singleton/reproduced-column suggestion.

Primary article: Robert C. Edgar, *Muscle5: High-accuracy alignment ensembles enable unbiased assessments of sequence homology and phylogeny*, Nature Communications 13:6968 (2022), [DOI 10.1038/s41467-022-34630-w](https://doi.org/10.1038/s41467-022-34630-w), [PMC9664440](https://pmc.ncbi.nlm.nih.gov/articles/PMC9664440/). The full indexed Methods text was inspected. The `n₂` statistic is columns appearing in **exactly two** replicates. Zero is the unperturbed seed; the source cycles the four guide permutations. The source does not provide a calibrated probability bound for its suggested criteria.

## Current primary implementation documentation

- [align command](https://drive5.com/muscle5/manual/cmd_align.html): `-perm`, `-perturb`, iteration and thread options, and requested replicate count.
- [diversified ensemble](https://drive5.com/muscle5/manual/diversified_ensemble.html): four guide variants and default 100 replicates.
- [HMM perturbations](https://drive5.com/muscle5/manual/hmm_perturbations.html): parameter perturbation and seed-zero semantics.
- [column confidence](https://drive5.com/muscle5/manual/colconf.html): position-sensitive column matching, including repeated letters.
- [EFA format](https://drive5.com/muscle5/manual/efa_file_format.html): `<label` followed by aligned FASTA.
- [official v5.3 release](https://github.com/rcedgar/muscle/releases/tag/v5.3): used for the included real integration check. The binary is not redistributed; URL, version, hash, and exact observed run are recorded.

The wrapper changes the external seed-selection protocol to independent uniform draws **with replacement**. A deterministic enumeration of seeds does not establish the sampling law needed for a confidence guarantee. Each formal seed is a four-tuple of scalar seeds; its coordinate outputs are the four actual invocations. Seed zero and arbitrary old ensembles can be training observations. They are not validation draws.

## Credited established work

- I. J. Good (1953), *The population frequencies of species and the estimation of population parameters*, [DOI 10.1093/biomet/40.3-4.237](https://doi.org/10.1093/biomet/40.3-4.237). Missing mass and species discovery are established subjects; observed singletons are not a newly introduced concept.
- C. J. Clopper and E. S. Pearson (1934), *The use of confidence or fiducial limits illustrated in the case of the binomial*, [DOI 10.1093/biomet/26.4.404](https://doi.org/10.1093/biomet/26.4.404). The zero-failure exact-binomial calculation is classical. The manuscript does not claim to invent it.
- F. Ayed, M. Battiston, F. Camerlenghi and S. Favaro (2021), *Consistent estimation of small masses in feature sampling*, [JMLR 22(6):1–28](https://www.jmlr.org/papers/v22/18-534.html). Feature missing mass/expected new-feature counts are related, but our event is any unseen column in a whole four-guide cycle, with arbitrary within-alignment dependence.
- [Official GUIDANCE overview](https://guidance.tau.ac.il/overview) and [author implementation repository](https://github.com/XseniaP/guidance_server_python): GUIDANCE3 already uses convergence stopping for score stabilization. The new package does not claim the first stopping rule for alignment ensembles.

Summable error spending, conditioning on past data, product sampling, and finite-set growth are elementary established methods. Novelty is limited to this source-faithful target/protocol, the literal valid-alignment obstructions to the two suggested shortcuts, and a complete implementation/formal preparation package. It remains subject to specialist review.

## Freshness and boundaries

The integration agent audited all 249 then-current repository PRs and found no exact `muscle5.2` work. A row-specific GitHub PR search also returned no match. Searches for published MUSCLE convergence work found the original suggestion and related ensemble methods, not an identified version of this exact calibrated controller. These bounded checks do not prove universal priority.

The row is explicitly marked **Partial**, because the original question does not define “sufficient diversity.” The explicit fresh-cycle probability objective is solved; unqualified biological or posterior convergence is not. The counterexample uses a distribution over real two-row alignments, not a claimed realization by MUSCLE’s actual seed map. No empirical speedup or biological accuracy improvement is claimed.
