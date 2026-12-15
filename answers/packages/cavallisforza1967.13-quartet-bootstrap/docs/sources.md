# Sources and interpretation

## Which fit the question concerns

Cavalli-Sforza and Edwards, [pp. 560–561 and 565–568](https://doi.org/10.1111/j.1558-5646.1967.tb03411.x), ask about the dimensions of the rooted tree chosen by their modified likelihood method. They suggest perturbing populations in character space. Tables 3 and 4 specify the coordinates, forms and prior odds. Equations (3) and (6) alternate a spatial likelihood fit at fixed times with a least-squares time fit at fixed positions. The conditional time solve can give negative intervals. The paper reports convergence for forms 6 and 15 and gives their node estimates in Tables 8 and 9.

The [rooted calculation](../checks/rooted.py) uses the printed axes, explicit ordered starts and a stopping rule. The set of accepted starts depends on initialization. The printed equation (2) uses the coefficient one on the squared distance divided by time. Under rounding to the nearest $10^{-4}$, [rational bounds from the tables](../checks/rounding.py) imply that its likelihood ratio is below $7/2$. The ratio $3.826$ reported on p. 566 is closer to the sensitivity calculation with coefficient $1/2$. This comparison cannot identify the historical program.

## The separate additive fit

Table 2, p. 563, gives $0.6871$ as the Fy chord for the Bantu and Korean samples and $0.7974$ as the arc. The caption formula gives approximately $0.746286$ from the printed arc. Using $0.7463$ reproduces the combined $1.0036$ at displayed precision and the additive fit in Table 7 within rounding error of the inputs. [The bootstrap data](../checks/results.json) include the printed and corrected variants. The input labels follow the paper. The resampling units are whole blood-group systems.

[Mihaescu and Pachter (2008)](https://arxiv.org/abs/0802.2395) treat least-squares edge estimation on a fixed tree. The quartet calculation uses the ordinary least-squares specialization and an explicit nonnegative optimization across splits. The star and ties have separate interpretations.

## Interpreting uncertainty

[Felsenstein (1985)](https://www.sfu.ca/biology/courses/bisc869/materials-qm/papers/felsenstein-1985-783.pdf) resamples characters and refits trees, with independence assumptions for a sampling interpretation. [Thompson (1975), §5.1](https://faculty.washington.edu/eathomp/Human_Evol_Trees.pdf) studies local support limits estimated from curvature for split times on other data and discusses competing forms. [Bickel (2022)](https://doi.org/10.1016/j.ympev.2021.107357) accounts for clade uncertainty in confidence intervals for branch lengths and divergence times. The standard deviations in the [manuscript](paper.pdf) describe the estimator under the specified displacement or empirical locus law. They do not calibrate sampling variation within the historical populations.
