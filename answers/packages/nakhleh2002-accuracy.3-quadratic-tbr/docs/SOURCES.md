# Sources and earlier attempts

## Formulation

Nakhleh, Moret, Roshan, St. John, Sun and Warnow, §3.3 and §6, compare DCM-NJ+MP with a one-order, no-swap greedy parsimony baseline. DCM-NJ+MP generates candidate trees using disk-covering and NJ at several distance thresholds, refines each candidate, and returns the best parsimony score. The question asks for a more thorough partial search with at most quadratic growth in the number of taxa that might improve topological accuracy relative to DCM-NJ+MP. In Table 1 the runtime comparison fixes alignment length at 500. [Original paper, §3.3 and §6](https://psb.stanford.edu/psb-online/proceedings/psb02/nakhleh.pdf), [question](../../../../questions/nakhleh2002-accuracy.3.json)

## Primary literature

- Ganapathy, Ramachandran and Warnow, Theorems 3–4 and §§5–6, obtain optimal NNI in linear time in the number of leaves and optimal SPR and 2-ECR in quadratic time at fixed alphabet and number of sites. Greedy insertion also takes quadratic time, and their algorithm for unrestricted TBR evaluates a cubic number of reconnections. This already answers the algorithmic clause. The present draft uses their summaries and smaller neighborhoods and adds a compressed exact search over selected whole TBR cuts. [Author PDF](https://www.cs.utexas.edu/~tandy/ganesh-paper60.pdf), [published chapter](https://doi.org/10.1007/978-3-540-39763-2_19)
- Goloboff, pp. 199–220, gives indirect Fitch scoring for regrafting a clipped clade and shows how to reject multiple placements with one check. Ganapathy et al. analyze a related use of state sets. The present minimum transform minimizes over pairs of signatures after assigning single-component penalties to unary terms. [Article](https://doi.org/10.1111/j.1096-0031.1996.tb00009.x)
- Komusiewicz, Linz, Morawietz and Schestag, §3, lower-bound running times in the move radius for parameterized local search under ETH, including NNI, SPR, TBR and ECR. The present algorithms handle one sweep and use the number of coupled sites at each cut as a separate parameter. [Proceedings paper](https://doi.org/10.4230/LIPIcs.CPM.2023.18)
- Fitch, pp. 406–410, describes scoring unit-cost parsimony by state sets. The article distinguishes the set of optimal states in successive traversals. Our attachment sets are full root-optimum sets at the specific prospective rooting. [Article](https://doi.org/10.2307/2412116)

## Catalogue and pull requests

The catalogue and all-state GitHub search did not find an earlier answer at the exact ID. Related work in this repository covers global weighted least-squares optimization and a strict weighted least-squares TBR local minimum. These address different scoring criteria and different source questions. [warnow1999.10 PR #1592](https://github.com/vltanh/phylogenetics-open-questions/pull/1592), [warnow1999.5 PR #1607](https://github.com/vltanh/phylogenetics-open-questions/pull/1607)
