# Quartet weighting and fit

On an additive quartet, the ordered four-point sums are `d_l=P` and `d_m=d_h=P+2I`, where `I` is the internal length and `P` is the pendant sum. Equation (1) of Avni, Cohen and Snir therefore gives `2I/(P+2I)`. They describe the same simplification at the start of p. 236. Their conclusion on p. 241 asks for properties of weighted quartet fit.

[Avni, Cohen and Snir, pp. 235–236 and 241](https://doi.org/10.1093/sysbio/syu087)

The printed Eq. (2) repeats the first quartet weight. The product of the two quartet weights agrees with the formula below Eq. (4), the symmetry of the comparison, and the TREE-QMC study implementation. Substituting the product into Eq. (3) gives the score analyzed here. The study implementation supplies empirical quartet weights. The metric theorems use the additive case of Eq. (1).

[TREE-QMC study score implementation](https://github.com/molloy-lab/tree-qmc-study/blob/9beae6f195c5cf0226364b22b477e3649f432899/han2023improving/tools/wQfit.py)

Grünewald, Huber, Moulton and Semple recover internal edge lengths from unnormalized quartet internal lengths. Yourdkhani and Rhodes use such internal lengths to reconstruct a metric tree with pendant lengths set by convention. The normalization in Eq. (1) couples internal and pendant lengths and removes the common scale.

[Grünewald et al., Theorem 1](https://doi.org/10.1007/s00285-007-0125-3) and [Yourdkhani and Rhodes, Theorem 4.2](https://doi.org/10.1007/s11538-020-00773-4)
