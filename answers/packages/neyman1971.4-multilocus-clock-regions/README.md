# Joint clock regions across molecules

Neyman asked for statistical theory when the discrete lineage structure and normalized split times are shared across molecules, while substitution rates can differ. His triplet has three possible outgroups and a time ratio in (0, 1). His four-taxon example uses ordered ratios on a caterpillar and independently varying ratios on a balanced tree. The common root age is the time unit. [Neyman (1971), pp. 7–12 and Eq. (15)](https://doi.org/10.1016/B978-0-12-307550-5.50005-8)

This draft gives a joint finite-sample confidence region for rooted topology and time ratios when each molecule has a known alphabet size and its own positive rate in the symmetric clock model. Pair-match binomial intervals imply bounds on the product of each shared age and its molecule's rate. Eliminating the rates gives a linear system in the age ratios on each topology. The result permits zero ages, simultaneous splits, and dependence between molecules. With two simulated molecules and 512 sites per molecule, the 95% region retains only the generating balanced topology and includes both generating cherry ages. [Manuscript PDF](docs/paper.pdf) · [TeX](docs/paper.tex)

The scope is partial. It covers heterogeneous molecule rates and known, possibly different, alphabet sizes. Unknown alphabet sizes, within-molecule rates that vary across sites, and general substitution matrices remain outside the result. Steel proves a topology consistency result for heterogeneous clock data, and the existing triplet draft handles an unknown alphabet with the full five-cell law for one molecule. [Steel (2011), Theorem 1(iii)](https://doi.org/10.1093/sysbio/syq069) · [Triplet PR #583](https://github.com/vltanh/phylogenetics-open-questions/pull/583)

Run the verification with Python 3.10 or newer.

    python checks/verify.py
    python checks/package.py --check

The checks compare rate elimination against direct interval intersection in 3,456 cases, test exact binomial noncoverage at 20 settings, and reproduce the four-taxon example. The rational implementation expands the exact confidence region outward when computing interval endpoints.

The [standalone Palomar source archive](submission.zip) includes the pinned Lean project, Challenge, Solution, comparator metadata, manuscript and rational checks. Four Lean proof holes remain and compilation was deferred. [Statement audit](docs/REPORT.md) · [Credits](docs/CREDITS.md)
