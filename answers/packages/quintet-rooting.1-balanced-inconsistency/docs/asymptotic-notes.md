# Sharper hand analysis: asymptotic QR error

This note strengthens the finite theorem in `paper.pdf`. It is a source-reviewed hand argument, not part of the paper's claimed Lean correspondence. The multinomial CLT, the Gaussian integration, and the limit-of-selection argument below have **not** been formalized or kernel-checked. The exact score algebra and the final parameter-ratio statements have complete uncompiled Lean drafts.

## Exact candidate error limit for the published cost

Let `p = B` and `q = D` be the balanced MSC probabilities in the paper. Let

- `H = f2 - f3 + f5 + f12 - f6 - f9`;
- `U = f5 - f12`;
- `V = f6 - f9`.

The paper proves that, in the population-order neighborhood, one of the two wrong caterpillars beats the true balanced root precisely when `2 |H| > |U| + |V|`. Direct multiplication of the multinomial covariance matrix gives

\[\sqrt{m}(H,U,V)\Rightarrow (Z_0,Z_1,Z_2),\qquad
\operatorname{Cov}(Z_0,Z_1,Z_2)=\operatorname{diag}(2p+4q,2q,2q).\]

The limiting Gaussian coordinates are independent. The four other rootings, ADR indices R59, R60, R67 and R105, each merge a D-probability topology with an E-probability topology in an invariant class. Since D>E, their population costs are strictly positive. The true root R76 and caterpillars R1,R2 have cost zero. Continuity and the law of large numbers exclude the other four roots with probability tending to one. The Gaussian boundary `2|Z0|=|Z1|+|Z2|` has probability zero, so arbitrary finite-sample tie-breaking does not change the limit.

Set `s=(2p+4q)/q`. A 45-degree rotation of two standard independent normals and the identity `|x+y|+|x-y|=2 max(|x|,|y|)` turn the cone into

\[\max(|G_1|,|G_2|)<\sqrt{s}|G_0|.\]

Spherical symmetry now gives the exact proposed limiting error formula

\[\rho(s)=\frac2\pi\arctan\frac{s}{\sqrt{1+2s}}.\]

One of the two square-pyramid cones has solid angle

\[\int_{-\sqrt{s}}^{\sqrt{s}}\int_{-\sqrt{s}}^{\sqrt{s}}
 (1+x^2+y^2)^{-3/2}\,dx\,dy
 =4\arctan\frac{s}{\sqrt{1+2s}}.\]

Twice this solid angle divided by 4π gives the formula. The same number is a lower bound on the limiting inferior error for every invariant weight λ≥1, because the finite comparison event persists under upweighting.

## Uniform constant and the worst-parameter family

For every positive balanced law, `p>q>0`, so `s>6`. The derivative of `s/sqrt(1+2s)` is positive, and consequently

\[\rho(s)>\rho(6)=\frac2\pi\arctan\frac6{\sqrt{13}}
 =0.6555253429569557\ldots.\]

With `Y=Z=1/2`, `q=17X/480` and `p=(40-23X)/480`. For `X=1/(t+1)`, `t>0`,

\[s=6+\frac{80t}{17}.\]

This family therefore has limiting error tending to one. At `X=Y=Z=1/2`, the ratio is `182/17`, giving approximately `0.73494600858`. The infimum `rho(6)` is approached as `X→1` with Y,Z fixed strictly between zero and one.

The algebraic claims `s>6` and the displayed family identity are the independent Palomar targets `ratio_gt_six` and `ratio_family`. They do not prove Gaussian convergence or the value of the Gaussian integral. The exact checker independently validates the multinomial covariance and ratio identities; it does not use Monte Carlo evidence for this probability claim.

## Background and status

The probability model is the published ADR balanced-quintet law (Allman, Degnan and Rhodes, 2011, Appendix B, DOI [10.1007/s00285-010-0355-7](https://doi.org/10.1007/s00285-010-0355-7)). The cost is the unordered-pair published QR cost (Tabatabaee, Sarker and Warnow, 2022, DOI [10.1093/bioinformatics/btac224](https://doi.org/10.1093/bioinformatics/btac224)). The multinomial CLT is standard multivariate asymptotic theory; see van der Vaart, *Asymptotic Statistics*, Chapter 2, DOI [10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256).

The finite, all-positive-parameter inconsistency theorem is already established by the accompanying elementary proof, independently of this note. The sharp asymptotic formula should receive a separate analytic and implementation-convention review before being promoted into the formal paper.
