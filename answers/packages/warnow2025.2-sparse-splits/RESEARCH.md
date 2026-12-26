# Sparse split estimation

[Warnow, Tabatabaee and Evans](https://doi.org/10.1089/cmb.2024.0710) define the binary level-1 class and switching model in Section 2.1.2. Section 5.2 describes ambiguity from incomplete coverage, including compatible data that hide a cycle and incompatible data that fail to determine placement. Section 6 asks for an estimate when the network is underdetermined. The output here contains a parsimonious fit and the features common to all feasible fits. A claim of unique recovery requires separation.

[Gusfield, Section 1.1 and Theorem 4.1](https://doi.org/10.1016/j.jcss.2004.12.009) gives a polynomial solution for complete binary rows and unknown ancestral states if a multiple-crossover galled tree exists. See the [author report](https://csiflabs.cs.ucdavis.edu/~gusfield/unrootedform.pdf) for the parent-choice convention. Each site may use its own parent at each hybrid. The optimization counts recombination nodes. The reduction in Section 7 of the [draft](docs/paper.pdf) handles bounded deletion and completion by repeated applications of this theorem. The independent estimator in [estimate.py](estimate.py) handles a lower cycle-length cutoff and shared error groups.

[Hoeffding, Theorem 2](https://doi.org/10.1080/01621459.1963.10500830) bounds a sum of independent random variables in bounded intervals. The indicators here test whether a masked column excludes a given rival. Adversarial errors can depend on the entire clean panel. Only the clean calls in the stochastic bound require independence.

[Formal assumptions](docs/REPORT.md) · [Executable checks](checks/verify.py) · [Manuscript](docs/paper.tex)
