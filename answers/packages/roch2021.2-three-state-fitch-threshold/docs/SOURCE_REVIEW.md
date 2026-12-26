# Sources for the three-state model

| Primary source | Material inspected and relevant finding |
|---|---|
| Roch and Wang (2021), *Sufficient condition for root reconstruction by parsimony on binary trees with general weights*, [DOI 10.1214/21-ECP423](https://doi.org/10.1214/21-ECP423), [author preprint](https://arxiv.org/pdf/1708.02524) | The discussion after Corollary 1.4 explicitly proposes extending the fixed-point-instability argument beyond two states, including constant edge weights. Its theorem is a two-state result. |
| Yang, Li, Dong and Grünewald (2011), *Analysis on the reconstruction accuracy of the Fitch method for inferring ancestral states*, [full article](https://link.springer.com/article/10.1186/1471-2105-12-18) | The complete-tree section studies multistate recurrences and estimates thresholds by Matlab simulation. These recurrences and the numerical phenomenon are prior work. |
| Yang et al., [Additional File 1](https://static-content.springer.com/esm/art:10.1186%2F1471-2105-12-18/MediaObjects/12859_2010_4335_MOESM1_ESM.PDF) | All three pages were inspected. It derives the general multistate recurrence; it does not give the algebraic three-state equilibrium, uniform attraction, or persistence proof supplied here. |
| Yang et al., [Additional File 2](https://static-content.springer.com/esm/art:10.1186%2F1471-2105-12-18/MediaObjects/12859_2010_4335_MOESM2_ESM.PDF) | The complete one-page supplement was inspected. It gives further recurrence and initialization details, not an exact three-state reconstruction-threshold proof. |
| Fitch (1971), *Toward defining the course of evolution: minimum change for a specific tree topology*, [DOI 10.2307/2412116](https://doi.org/10.2307/2412116) | Background attribution for the estimator. The package defines and checks the literal intersection-if-nonempty, otherwise-union operation directly. No theorem from this source is imported as an axiom. |

Searches covered multistate Fitch reconstruction, complete binary trees,
three-state thresholds, fixed-point instability, and the Roch/Wang and
Yang/Li/Dong/Grünewald follow-up literature. Both general web search systems and
full primary sources were used. No existing exact proof of the present
uniform three-state statement was located. This records the search performed;
it does not certify exhaustive novelty or replace specialist peer review.

## Scope

The results concern Fitch reconstruction on complete binary trees. They leave the interval between 0.7548 and 0.76, irregular cutsets, general edge assignments and other alphabets open. The negative result does not rule out other estimators.
