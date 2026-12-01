# Research and prior-work audit

Question: `cai2020.1` in the catalogue's theoretical Likelihood and Bayesian inference section. Audit date: 29 November 2026, America/Chicago client date. The source appeared online in 2020 and in the 2021 volume.

## Repository audit

The parent task inspected the catalogue and all remotely visible branches/PR material before selecting this problem. The baseline was commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`. The initial pass covered 308 remote refs and 286 PRs; the pre-push pass covered 363 refs and 328 PRs. A final title/body recheck of the latest 100 PRs through #407 complemented the initial complete PR scan. There was no previous exact `cai2020.1` directory or PR and no matching star-variance treatment. Other already-worked questions were excluded. The structured initial and pre-push record is in `checks/repository_audit.json`.

The reference layout is `fischer2025-perfect.3-fixing-taxon-extremum`. This question contributes one independent directory and does not edit shared catalogue records.

## Original statement checked

R. Cai and C. Ané, *Assessing the fit of the multi-species network coalescent to multi-locus data*, Bioinformatics 37(5), 634–641 (2021), DOI [10.1093/bioinformatics/btaa863](https://doi.org/10.1093/bioinformatics/btaa863).

The [NSF-hosted article and supplement](https://par.nsf.gov/servlets/purl/10225145) were read together. Section 4.2 derives an asymptotic variance expression and then conjectures star minimization. Section 3.2 estimates a source-centred second moment in finite simulations. The supplement's quartet indexing, uniform margins and two/three-overlap joint matrices were checked directly. The finite result therefore keeps the actual marginal rejection probability and its bias term; it does not substitute a new statistic or silently interpret the finite example as closure of the asymptotic conjecture.

## Literature search

Searches included the exact title, author publication pages, DOI, article citations and follow-up uses of the outlier test, as well as combinations of:

- `Cai Ane star phylogeny variance conjecture`;
- `star phylogeny variance lower bound counterexample`;
- `quartet variance star coalescent lower bound counterexample`;
- `exchangeable structured coalescent quartet`;
- `star variance 37/225`, `19/105`, and the published variance constants;
- `Cai Ane correction erratum variance star`;
- `structured coalescent exchangeable balanced gene tree`.

Both general search engines and source-hosted papers/documentation were checked. The searches returned the original paper, its supplement, method documentation and applications; no resolving theorem, correction of these tables, or matching two-deme counterexample was located. This is a documented search outcome, not a guarantee that no earlier result exists. No contact with the original authors has been made.

## Background used, not claimed new

- J. F. C. Kingman, *The coalescent*, Stochastic Processes and their Applications 13 (1982), 235–248, [doi:10.1016/0304-4149(82)90011-4](https://doi.org/10.1016/0304-4149(82)90011-4): exchangeability and restriction consistency.
- Finite continuous-time Markov backward equations and their uniqueness identify the rational coefficient certificate with the two-deme probability. The certificate equations are new finite calculations here; the general method is standard.
- C. A. J. Klaassen and J. A. Wellner, *Efficient estimation in the bivariate normal copula model: normal margins are least favourable*, Bernoulli 3(1) (1997), 55–77, [doi:10.2307/3318652](https://doi.org/10.2307/3318652): Hermite covariance expansion. The [author manuscript](https://sites.stat.washington.edu/jaw/JAW-papers/jaw-klaassen-97Berntxt.pdf), Section 6, equations 6.84, 6.88 and 6.93, gives the expansion used in the analytic discussion; published numbering may differ.
- [NIST DLMF §18.18](https://dlmf.nist.gov/18.18), equations 18.18.27–28: Hille–Hardy and Mehler formulas underlying the numerical Laguerre interpretation.

The corrected finite laws, witness calculations and finite whole-data gap are the claimed contribution. Gaussian expansions, central limit theory, Markov backward equations and count convolution are not presented as new general techniques.

## Independent checks and review

The star laws were calculated using two different state spaces: direct ranked-merger histories and rooted labelled topologies weighted by compatible rankings. The two-deme polynomial was derived independently using labelled forests and canonical unlabelled shapes. The finite moment gap was obtained both from pair tables and from every weighted triple of the 105 complete gene topologies.

Parallel agents reviewed the network realization, covariance and Hermite argument, and the finite-law/variance and CTMC certificate boundaries. A separate agent generated and audited the independent Palomar environments. These are source reviews by AI agents, not human peer review or formal execution.
