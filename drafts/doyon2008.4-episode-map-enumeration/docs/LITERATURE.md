# Literature and problem-selection record

Reviewed for this draft on 29 November 2026. The original question is a broad
research direction, so progress must be separated from closing it.

## Original question

The catalogue contains identical requests in `doyon2008.4` and `doyon2009.4`:
extend reconciliation-space exploration to multiple gene duplications. This
question appears in §6 of the 2008 chapter, p. 12, and in §6 of the 2009 article,
p. 1417. PR #69 supplies the single curated package for this extension.
[2008 chapter](https://www.cecm.sfu.ca/~cchauve/Publications/RCG08b.pdf) · [2009 article](https://www.cecm.sfu.ca/~cchauve/Publications/JCB_RCG08_2.pdf#page=19)

## Routes screened before selecting the result

| Route | Evidence | Decision |
| --- | --- | --- |
| One optimum for fixed-tree minimum episodes | [Bansal–Eulenstein 2008](https://doi.org/10.1093/bioinformatics/btn150), [Luo et al. 2011](https://doi.org/10.1109/TCBB.2009.52), [Paszek–Górecki 2018](https://doi.org/10.1109/TCBB.2017.2706679) | Established prior work; do not claim a new minimizer. |
| Maximum-path episode objective | [Paszek, Tiuryn and Górecki 2020](https://doi.org/10.1016/j.compbiolchem.2020.107260) | Quadratic-time optimization of the largest number of episodes along a species-tree path under minimum-duplication constraints, with comparisons to the total ME score. |
| General monotone interval ME optimization | [Czabarka–Székely–Vision, arXiv:1209.5699](https://arxiv.org/abs/1209.5699), discrete Theorem 3.1 and Section 4 | Use the published min–max theorem and greedy optimizer as an external interface. |
| Likelihood exploration (`doyon2008.5`) | [Doyon–Hamel–Chauve 2012, online 2011](https://doi.org/10.1109/TCBB.2011.64), exhaustive and probabilistic exploration | Already directly addressed by follow-up work; not selected as an allegedly new result. |
| Variable species trees and the GD model | [Fellows–Hallett–Stege 1998](https://doi.org/10.1007/3-540-49381-6_37); [2018 episode-model discussion](https://doi.org/10.1186/s12864-018-4623-z) | Distinct harder model; do not conflate its question with fixed-tree interval ME. |
| All optimum/budgeted location maps after arbitrary pins | No explicit polynomial-delay all-map statement found in the reviewed primary sources | Selected as a modest algorithmic extension; absence from this search is not a proof of priority. |

## Published optimizer interface actually needed

Czabarka, Székely and Vision allow finite nonbinary rooted trees and duplication
intervals whose lower and upper endpoints are each monotone with the gene ancestor
order. Their discrete model requires comparable duplications to be assigned to
distinct episode copies when they share a site; unrelated duplications may share.
The score for a location map is therefore the sum of maximum same-site chain lengths.

The normalization theorem retains all feasible location maps while restoring both
endpoint monotonicity requirements after arbitrary coordinate pins. This is the
specific hypothesis check needed before calling the published optimizer. The
optimizer's correctness is cited, not axiomatized in Lean. The Python version uses
a straightforward polynomial implementation rather than claiming the best known
linear bound. The formal paper does not depend on the fastest implementation.

## What is claimed and what remains open

The order-envelope proof and prefix self-reduction are standard techniques. The
contribution of this draft is their exact integration for pinned discrete interval
ME maps, with arbitrary budget support queries, a duplicate-free enumeration
interface and explicit model/proof boundaries. It is not a claim of a new
minimization theorem or an exhaustive literature novelty certification.

The output quotient matters: maps are distinguished by event-to-species locations.
All episode partitions consistent with the same map are not enumerated. Optional
event changes, the GD rule, species-tree inference, weighted losses and continuous
times remain outside. Counting and uniform sampling are not supplied by a
polynomial-delay iterator; the exponential anchored family illustrates why direct
listing may remain costly.

The existing GDL result branches in the repository were also screened. Their
single-family reconciliation enumeration, nonbinary-loss, polytomy, DrML and
leaf-removal results do not supply this episode-location-map result. No other
branch is imported by the package, and no question is marked solved here.
