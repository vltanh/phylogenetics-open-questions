# An end-erosion block process for Mitchison's tree-HMM

[Paper PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone Palomar source](submission/mitchison1999.2-palomar.zip)

Mitchison's Fig. 9 proposes a chain of match-state blocks. Insertions introduce fresh match states between current blocks. Deletion trims existing blocks at their ends and cannot restore their former match states. The draft gives that architecture a normalized rooted continuous-time law. Poisson births receive distinct anchors, each block retains a shrinking interval of its original offsets, and each surviving offset has its own substitution profile. [Mitchison, pp. 21–22 and Fig. 9](https://doi.org/10.1007/PL00006524)

An interval-state pruning pass and separate site pruning passes evaluate one block's joint leaf mark. Poisson thinning then gives the probability of an ordered visible block alignment. A prefix recurrence sums over ordered block alignments given only unaligned leaf words, including their hidden boundaries and offsets. It uses polynomially many arithmetic operations for fixed leaf count and maximum block length after computing the matrix kernels. The model assumes uniform independent birth anchors and erosion independent of substitution. The draft addresses the architecture and exact likelihood under these assumptions. Structural benchmarking remains empirical.

TKF91 gives fresh residue ancestry. TKF92 replaces single residues with indivisible fragments. The Poisson indel process supplies the single-site case and the ordering and thinning machinery. GeoPIP assigns rates to alignment segments that each evolve by a character PIP. Here each individual birth introduces one labelled block with a shared erosion process. [TKF91](https://doi.org/10.1007/BF02193625), [TKF92](https://doi.org/10.1007/BF00163848), [PIP, §§2–3](https://doi.org/10.1073/pnas.1220450110), [GeoPIP, pp. 701–702](https://doi.org/10.1093/sysbio/syx033)

Run the standard-library checker with Python 3.10 or newer.

    python checks/verify.py
    python checks/review.py

It compares exact rational interval and site pruning with direct inherited-state enumeration, checks raw-prefix coefficients against ordered mark enumeration, and checks the Poisson factorial for short lists. The finite tree check uses rational stochastic kernels supplied directly.

The independent check evaluates occupation integrals for a pure-death process and enumerates the ordered placements of hidden marks.

Lean covers finite generator normalization and semigroup composition, irreversible erosion, integrated age subdivision, the interval and site likelihood factorization, descendant-only emission, the interval assignment bound, linear origin integration and the ordered Poisson thinning identity. The almost sure distinctness of anchors, marked Poisson coupling of subdivision, joint retained-symbol semigroup, stationary birth prior, normalization of visibility intensities, the raw prefix recurrence and its complexity are manuscript results. The package pins the toolchain and Mathlib manifest.
