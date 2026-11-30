# Primary-source and novelty review

Review date: 30 November 2026 UTC. Original question: `roch2021.2`.

## Exact catalogue request

> Use the proof method (instability of the fixed point of the Fitch recurrence at accuracy 1/2) to extend the results beyond the two-state case, where the higher dimension of the system makes an explicit limit hard to derive even for constant edge weights.

The selected task is the constant-edge three-state case. The accompanying
[selection audit](SELECTION_AUDIT.md) records the repository-wide history,
remote-ref and all-state pull-request search. No earlier question-specific
package or PR for `roch2021.2` was found in that snapshot or in the final
all-state PR recheck. Work on `roch2021.1` and `gascuel2010.3` was excluded.

## Sources inspected

| Primary source | Material inspected and relevant finding |
| --- | --- |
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

## What is and is not new in this draft

The draft credits Yang et al. for the multistate recurrence and numerical
threshold observations. Re-deriving that recurrence is a model-verification
step, not a novelty claim. The claimed contribution is an exact algebraic
three-state sufficient boundary together with the full route from its unstable
signal direction to an accuracy advantage bounded away from zero at every
height for actual exact-leaf observations.

The continuation rechecked the Roch/Wang discussion and the Yang et al.
complete-tree section. Searches for three-state Fitch/parsimony thresholds
again found no exact proof of the specific interval theorem supplied here.
Results about optimal reconstruction from all observations do not by
themselves settle the accuracy of the fixed Fitch estimator.

The original broad question is **Partial**. The strengthened draft now proves
an explicit all-height advantage throughout `[19/25,61/80]`, including the
linear critical point, and shows linear instability is not necessary.
It does not identify the true global phase boundary or prove unequal-edge,
arbitrary-cutset or larger-alphabet results. The restricted theorems are
**Claimed**, with mathematically and source-reviewed but uncompiled Lean drafts.
