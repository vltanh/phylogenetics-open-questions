# Research checkpoint — Willis 2019, question 3

Date: 29 November 2026. This is a new question directory; no catalogue edits.

## Original target and exclusions

Willis, *Confidence sets for phylogenetic trees*, JASA 114 (2019), 235–244,
DOI https://doi.org/10.1080/01621459.2017.1395342, §7.2 (p. 242), asks whether
differing uncertainty in the estimated trees used as observations can enter the
confidence-set method through meta-analysis. Primary author version:
https://arxiv.org/pdf/1607.08288, v2 dated 13 October 2017, §7.2 at PDF p. 25.

The original target is not claimed fully solved. The present direction is sharp
identification from study summaries on open books, followed by a deterministic
transfer of calibrated score bounds to tree confidence regions.

Earlier candidates were screened before selecting this one. Miller 2015.1 has a
precise unbounded-degree target but would require a new CAT(0) geometric
construction beyond known algebraic-complexity examples. General sticky tests
and stratified CLTs overlap current work (Lammers–Nye–Huckemann,
https://arxiv.org/abs/2407.03977). Basic consensus comparisons and barycenter
nonassociativity are already published and are not presented as discoveries.

Willis–Bell, *Uncertainty in phylogenetic tree estimates* (2018),
https://doi.org/10.1080/10618600.2017.1391697,
https://arxiv.org/pdf/1611.03456, describes Gaussian log-map uncertainty
visualization. Its §4.1 explicitly distinguishes its visualization contours
from confidence or prediction sets. We credit it and do not claim to introduce
uncertainty weighting or log-map uncertainty.

Sturm (2003), https://doi.org/10.1090/conm/338/06080, already gives the spider
barycenter formula and a tripod failure of replacing distributions by their
barycenters. Hotz et al. (2013), https://doi.org/10.1214/12-AAP899, develops
open-book folded coordinates. These are background, not the new result.

## Precise route

There are k >= 3 rays. For study i, its mean is either the origin or radius r_i>0
on a specified ray. Its Fréchet variance is v_i. Fixed weights w_i are
nonnegative and sum to one. Let j be the winning ray of the weighted means:

U_j = sum_{mean_i lies on j} w_i r_i - sum_{other i} w_i r_i > 0.

The exact set of barycenters of mixtures of all finite uncertainty laws with those
study means and variances is the segment on j with radial coordinate

[max(0,L_j), U_j],
L_j = sum_{mean_i lies on j} w_i r_i
      - sum_{other i} w_i sqrt(r_i^2+v_i).

An origin mean counts among the other studies for every j, even though its
reported radius is zero. If there is no positive U_j, the mixture mean is
exactly the origin for every compatible family of laws. There is at most one
positive U_j. Every point in the interval has a realization with at most three
nonzero-weight atoms per study, independently of the number of rays.

The two-page line is different: mean pooling is exact regardless of variance.
The third page is required to attain the lower endpoint while keeping a
different study mean fixed.

Folded first moments are universally sufficient for pooling, and any difference
in one folded coordinate can be exposed by mixing with a sufficiently distant
point mass on that ray. Thus they characterize universal pooling equivalence.
The barycenter map is 1-Lipschitz from folded scores in sup norm to the spider
metric. Calibrated simultaneous score errors therefore produce confidence balls.
The identification interval itself is not assigned a confidence level.

Products use per-factor variances, not one total variance. Squared product
distance separates across factors even when observed coordinates are dependent.
Independent products are used only to realize extremizers. BHV backbones with
arbitrarily many disjoint degree-four vertices supply product-of-tripod
subspaces for arbitrary taxon counts.

## Proof construction

For a law, m_j=E[R 1_{ray=j}], M=sum m_j, Q=E[R^2], f_j=2m_j-M.
Risk on ray j at radius t is Q+t^2-2t f_j. Moment feasibility is m_j>=0,
M^2<=Q, and M=0 implies Q=0. The last condition is essential: M=0,Q>0
does not correspond to a probability law.

Every feasible moment vector has a canonical atomic realization: for M,Q>0,
put mass m_j M/Q at radius Q/M on ray j and the remaining mass
1-M^2/Q at the origin. The zero case is a point mass at the origin.

For an off-target study with nonzero mean radius r on ray a != j, every folded
score f in [-sqrt(Q),-r] is realized by choosing a third ray c, M=-f,
m_a=(M+r)/2, m_c=(M-r)/2, all other moments zero. For an origin mean,
negative f is realized by equal moments -f/2 on two rays other than j;
f=0 is realized by equal moments sqrt(Q)/2 on j and another ray.
These constructions also handle variance zero, with the all-zero moment case
treated separately.

## Concrete nonidentifiability example

Weights 3/4 and 1/4. Study 1 is deterministic at radius 1 on A. Study 2 has
mean radius 1 on B and variance 8. One compatible law is radius 9 on B with
probability 1/9, otherwise the origin. Another is radius 3 on B with probability
2/3 and radius 3 on C with probability 1/3. Their own-base signed log means and
variances agree, but the pooled means have radii 1/2 and 0 on A.

## Status

The route is complete as a source-reviewed paper, eight Lean modules, 27
independent Palomar targets, and exact finite-law certificates. The sharp bound,
three-atom construction, information equivalence, stability, and normalized
actual-law bridges are in place. Products use a dependent page family so their
numbers of resolution choices may differ. The seven-page manuscript has been
rendered and visually reviewed. Lean has not been compiled.

The regression suite passed 91 summary families, 364 attained points, 1,276
direct-law certificates, the positive-variance origin boundary, the line case,
and BHV split certificates through twenty independent tripods. These finite
checks support the all-size proofs; they do not establish the theorem by
enumeration.

The same inequalities analytically extend to arbitrary finite-second-moment
laws: radial integrability, the second-moment inequality, zero expectation for a
nonnegative variable, and quadratic risk expansion suffice. The full Lean
integration bridge is a recorded checkpoint. This is not a claimed geometric
failure for nonatomic laws. General BHV meta-analysis, calibration under a
sampling model, and coupled total-variance allocation in products remain open.
