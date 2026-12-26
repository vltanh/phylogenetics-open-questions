# Sources and scope

Frohn asks for the gaps of the parental formulation and the related Fischer softwired formulation. His parental rows bound total root mass by one, bound internal mass by the incoming totals and charge state-wise deficits separately from the leaf deficits. [SSRN Formulation 1, (3)–(8), pp. 13–14 and §6, p. 18](https://doi.org/10.2139/ssrn.7070483), [arXiv v3, Formulation 3, (21)–(26), p. 22](https://arxiv.org/abs/2606.26919v3)

The Fischer softwired rows use one-hot state variables, one unit of selection at each reticulation, and two signed coordinate inequalities with a subtraction of $1-y_e$. Frohn and Kelk’s triangle reduction preserves the integer score, and their approximation compares to the integer optimum. The bounds here use the native rows on the input topology. The normal examples have no shortcuts. [Fischer et al., §6, p. 581](https://doi.org/10.1137/140959948), [Frohn and Kelk, Observation 1 and Proposition 4](https://doi.org/10.1007/s10479-024-06452-0)

Schmidt and Raphael’s tree-labeling-polytope formulation has its own relaxation. Its bounds and solver experiments apply to that formulation. [Corollary 3 and Methods](https://doi.org/10.1016/j.cels.2026.101615)

The Lean Solution verifies the common zero-denominator instance and the local charge inequalities. The manuscript proves the full tree-child bounds, normal-spine and level-one constructions, and the sharp softwired ratio. The executable checks rational feasible witnesses and uses a numerical solver to compare small LP and integer optima. [Lean declarations](lean/NativeParsimonyLP/Main.lean), [Executable checks](checks/verify.py)
