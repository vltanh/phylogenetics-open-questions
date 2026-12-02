# An end-erosion block process for Mitchison's tree-HMM

[Paper PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone Palomar source](submission/mitchison1999.2-palomar.zip)

Mitchison's Fig. 9 proposes a chain of match-state blocks. Insertions introduce fresh match states between current blocks. Deletion trims existing blocks at their ends and cannot restore their former match states. The draft gives that architecture a normalized rooted continuous-time law. Poisson births receive distinct anchors, each block retains a shrinking interval of its original offsets, and each surviving offset has its own substitution profile. [Mitchison, pp. 21–22 and Fig. 9](https://doi.org/10.1007/PL00006524)

An interval-state pruning pass and separate site pruning passes evaluate one block's joint leaf mark. Poisson thinning then gives the probability of an ordered visible block alignment. A prefix recurrence sums over ordered block alignments given only unaligned leaf words, including their hidden boundaries and offsets. It uses polynomially many arithmetic operations for fixed leaf count and maximum block length after computing the matrix kernels. The model assumes uniform independent birth anchors and erosion independent of substitution. The draft addresses the architecture and exact likelihood under these assumptions. Structural benchmarking remains empirical.

TKF91 already gives fresh residue ancestry. TKF92 replaces single residues with indivisible fragments. The Poisson indel process supplies the single-site case and the ordering and thinning machinery. GeoPIP assigns rates to alignment segments that each evolve by a character PIP. Here each individual birth introduces one labelled block with a shared erosion process. [TKF91](https://doi.org/10.1007/BF02193625), [TKF92](https://doi.org/10.1007/BF00163848), [PIP, §§2–3](https://doi.org/10.1073/pnas.1220450110), [GeoPIP, pp. 701–702](https://doi.org/10.1093/sysbio/syx033)

Run the standard-library checker with Python 3.10 or newer.

    python checks/verify.py

It compares exact rational interval and site pruning with direct inherited-state enumeration, checks raw-prefix coefficients against ordered mark enumeration, and checks the Poisson factorial for short lists. The finite tree check uses rational stochastic kernels supplied directly.

The Lean draft contains thirteen theorem statements and thirteen explicit unfinished proofs. It represents interval and symbol kernels, the subdivision identities, age integration, visible-list weights and the prefix likelihood. The measure-level coupling of birth processes under subdivision and runtime analysis are explained in the paper. Lean and Comparator compilation were deferred. See the pinned toolchain and manifest in [lean/](lean/).

Research direction by The-Anh Vu-Le. OpenAI Codex developed the model and proofs, implemented the checker, and drafted the Lean and Palomar statements. Mitchison and the cited authors receive credit for their proposals and prior results.
