# Joint limits for Yule tree balance

For rooted binary Yule trees, Shao and Sokal's \(B_1\) and the two Fusco–Cronk corrections of Purvis, Katzourakis and Agapow have a joint nonsingular Gaussian limit after centering and square-root scaling. The corrected tree means divide by different random totals. Their limiting covariance block has closed entries in \(\log 2\), \(\zeta(2)\), and \(\zeta(3)\). [Manuscript](docs/paper.pdf) · [Original question, Remark 4](https://doi.org/10.1214/105051606000000547)

The proof uses equal-height, equal-size fringe replacements to certify positive definiteness. It includes a contraction argument that permits a root toll depending on the full fringe shape. Holmgren and Janson's bounded-fringe theorem supplies the variance limits. [Published limit theorem, Corollary 1.15](https://doi.org/10.1214/EJP.v20-3627)

Lean proves lower bounds for the two random denominators, verifies the exact fringe determinant and checks the partial fractions and constants used in the covariance calculation. The probabilistic limit, covariance convergence and contraction arguments are proved in the manuscript. Run `python checks/verify.py` to check the finite Yule sums and a numerical evaluation of the limiting covariance series. [Proof scope](docs/REPORT.md) · [Source archive](palomar-source.zip)
