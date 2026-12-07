# CYK and Inside null laws for a local stem profile

Draft answer to `eddy2008.3`. Eddy's Discussion proposes extending the local alignment score conjectures to CYK and Inside in profile stochastic context-free grammars. The manuscript studies a synthetic nested stem with positive, correlated pair emissions, uniform contiguous profile fragments and a neutral three-symbol loop. [Eddy, Discussion p. 11 and Figure 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC2396288/) · [Manuscript](docs/paper.pdf)

Under a uniform iid null, any two center scans are independent because the union of their pairings is a forest. A count-vector calculation gives exact one-center tails and a finite Poisson calibration bound for the scan. With depth proportional to log target length, the CYK law has a unit-slope Gumbel regime, a critical-window correction and a short-profile saturation regime. Inside has a bulk limit and an upper-tail rate that changes from linear to strictly convex when the depth cap forces atypically large increments. At fixed depth, the rescaled Inside score has a Gaussian limit.

RSEARCH and Infernal estimate hit significance from simulated tails. Kolbe and Eddy's truncated-alignment model marginalizes unobserved structural partners. The results here concern whole-target scores under the specified synthetic model. General branching and gapped grammars and database-hit calibration remain open. [RSEARCH, Calculation of statistical significance](https://doi.org/10.1186/1471-2105-4-44) · [Infernal 1.0, Sections 2 and 3](https://doi.org/10.1093/bioinformatics/btp157) · [Kolbe and Eddy, Sections 2.1 and 2.2](https://doi.org/10.1093/bioinformatics/btp154)

The synthetic checks compare exact score calculations, forest ranks, strict threshold tails and score moments. Independent word enumeration also checks overlapping scan laws and the finite calibration inequality.

    python3 checks/verify.py
    python3 checks/verify_independent.py

Lean verifies finite score identities, pair marginals and tilt, the uniform forest relabeling, nonreturn for iterated alternating reflections, and the deterministic CYK endpoint and its attainment. The scan independence application, count-vector and Poisson bounds, and probability limits are manuscript arguments.

    cd lean
    lake build
    lake env lean scripts/Audit.lean

The [standalone archive](submission/palomar-submission.tar.gz) contains the manuscript, checks, Lean project and [statement map](lean/palomar/PairedStemOdds/formalization.yaml).

Sean R. Eddy posed the question and specified the local length architecture. The-Anh Vu-Le directed the research.
