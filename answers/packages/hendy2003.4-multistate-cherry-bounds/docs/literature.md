# Literature and scope audit

This is a research draft for `hendy2003.4`, not a claim that a specialist priority
review has established novelty. Searches on 29 November 2026 (Chicago) covered the exact
question identifiers, original title, and combinations of cherry, likelihood
bound, group-based, Kimura, and Jukes--Cantor. Direct authenticated repository
PR search returned no `hendy2003` or `chor2000-likelihood` matches. The root agent
also screened 213 PR titles and bodies before assigning this question.

## Primary question

**Result status: Claimed.** The continuation scope audit reread the model
declaration on p. ii67, the four-state request on p. ii71, and the discussion
on p. ii72. The original result assumes a homogeneous molecular clock;
violating the clock is listed as a separate investigation. The present theorem
therefore answers the requested JC/K2P/K3P extension without introducing a
new clock restriction. This is a claim of coverage, not an assertion of
established novelty or external human review. The integrated package now passes the pinned build, all 36 original target audits and both kernels.

M. D. Hendy and B. R. Holland (2003), *Upper bounds on maximum likelihood for
phylogenetic trees*, Bioinformatics 19(Suppl. 2), ii66--ii72.
DOI: <https://doi.org/10.1093/bioinformatics/btg1062>.
The full text was read in the author's uploaded publication:
<https://www.academia.edu/11516029/Upper_bounds_on_maximum_likelihood_for_phylogenetic_trees>.
The former author-hosted PDF link is
<https://awcmee.massey.ac.nz/people/bholland/pdf/HendyHolland2003.pdf>;
it was unavailable during this session. The full-text transcription includes
Theorem 3, its proof, and Equations (9)--(15).

The paper uses relative pattern frequencies and the sequence-length root of
the likelihood. Its Theorem 3 removes a cherry from a molecular-clock binary
tree and bounds the likelihood by the product of the two restricted likelihoods
and an explicit correction. It proposes iteration over larger trees and asks
for extensions to JC, K2P and K3P. Our formulas use integer pattern counts and
ordinary products of site probabilities. Taking the sequence-length root gives
the original normalization. For two states, our correction is exactly the
Theorem 3 paired correction, including its factor one half. Complementary
pairs are counted once, as in the explicit five-leaf Equation (14). The
transcription of the product index in Equation (9) can look as though both
representatives are included; doing so would duplicate each correction factor.

Later four-state analytic work is acknowledged: B. Chor, M. D. Hendy and
S. Snir (2006), *Maximum likelihood Jukes--Cantor triplets: analytic solutions*,
Molecular Biology and Evolution 23(3), 626--632,
<https://doi.org/10.1093/molbev/msj069>. The published abstract and author
publication record were inspected. It treats exact clock triplet fitting;
the present result concerns an arbitrary-leaf upper-bound recursion. The
elementary clipped JC pair optimizer is not claimed as a new discovery.

## What is standard, and what this draft contributes

Group-based independent increments, finite-sum pruning, multinomial maximum
likelihood, likelihood-ratio upper certificates, and pooling for order-constrained
multinomials are background mathematics. Boundary nonidentifiability is not a
new discovery. We use them explicitly rather than claim them as new.

The intended contribution is the exact generalization of the cherry correction
to every finite elementary abelian 2-group, an explicit proof from the two equal
cherry transition kernels and arbitrary latent outside evolution, and a usable
rational pruning implementation. The correction is optimal over the stated
orbit-mass relaxation; that does **not** mean it is always attained by a
phylogenetic tree. The optional pooled pair bound is optimal over a separate
order-constrained simplex relaxation; it is not an exact K3P two-leaf MLE claim.

The bound requires identical transition kernels on the two cherry arms. A
homogeneous molecular clock supplies this condition for JC, K2P and K3P,
including after marginalizing removed leaves. Arbitrary unequal pendant
branches do not satisfy the swap identity used in the proof. A computational
counterexample check records this limitation.

## Stopped exploration: `chor2000-likelihood.2`

We first investigated B. Chor, M. D. Hendy, B. R. Holland and D. Penny (2000),
*Multiple Maxima of Likelihood in Phylogenetic Trees: An Analytic Approach*,
Molecular Biology and Evolution 17(10), 1529--1541.
DOI: <https://doi.org/10.1093/oxfordjournals.molbev.a026252>.
The full original paper was obtained from the author's site:
<https://www.cs.tau.ac.il/research/benny.chor/MBE.pdf>.

Page 1531 defines the observed spectrum as the counts of complement-paired
site patterns. These are **not** the Fourier/Hadamard coordinates. The initial
ML domain includes substitution probabilities up to one half, but the authors
then explicitly restrict their analysis to probabilities strictly below one
half, so all edge lengths remain finite. Page 1537 again imposes this finite
edge restriction. The conjectural observation on page 1539 concerns absence
of continuous ML sets when every observed pattern count is nonzero.

A reset-boundary construction can have a uniform fitted distribution and
continuously many edge parameters. This does not answer the intended finite
edge question. Negative empirical Fourier coordinates can also produce a
boundary optimum, but the original paper calls data conservative only when all
Hadamard coordinates are positive. No finite-edge counterexample or proof was
established in the exploration timebox, and no Chor package was created.

Related primary sources inspected to guard against rediscovering boundary
phenomena:

- D. Kosta and K. Kubjas (2019), *Maximum Likelihood Estimation of Symmetric
  Group-Based Models via Numerical Algebraic Geometry*, Bulletin of Mathematical
  Biology 81, 337--360. DOI <https://doi.org/10.1007/s11538-018-0523-2>.
  Publication PDF:
  <https://acris.aalto.fi/ws/portalfiles/portal/31411986/Kosta_Kubjas2019_Article_MaximumLikelihoodEstimationOfS.pdf>.
  Their introduction and worked tripod example explicitly address nonexistence
  of finite-edge MLEs at infinite-length boundaries.
- *Maximum Likelihood Estimation for Unrooted 3-Leaf Trees: An Analytic Solution
  for the CFN Model* (2024), DOI
  <https://doi.org/10.1007/s11538-024-01340-x>.
  This supplies a generic three-leaf classification, including infinite-edge
  limiting cases. It reinforces the decision not to market boundary behaviour
  as a solution to the finite-edge continuum conjecture.

These searches are a documented screening, not proof of absence of prior work.

## Integration source review — 30 November 2026

The complete original publisher PDF was read from the catalogue paper collection. Page ii67 gives the molecular-clock model, p.ii71 asks for JC/K2P/K3P extensions, and p.ii72 treats clock violations separately. The simulation parameterization uses a common rate and node times. The new equal-arm kernels therefore retain the original clock setting. General unequal-arm kernels remain outside the result; the supplied positive JC counterexample demonstrates that boundary.

A refreshed primary-source search also inspected Refaat and Darwiche, [*An Upper Bound on the Global Optimum in Parameter Estimation* (UAI2015)](https://www.auai.org/uai2015/proceedings/papers/114.pdf). Its general Bayesian-network/MRF decomposition uses fully observed variables; Section6 cites Hendy–Holland as related prior work. It does not give the equal-arm four-state swap-orbit correction or its exact cell relaxation. This is relevant general likelihood-bound background, rather than a verified complete answer to this precise extension request.

No complete published resolution of this exact arbitrary-taxon JC/K2P/K3P cherry correction was verified in the bounded source review. The result remains unpublished and Claimed. No duplicate whole contribution was found in the catalogue; the separate clock-search and nonclock questions have different scopes.
