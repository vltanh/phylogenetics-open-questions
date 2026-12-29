# Source audit

Yang, PAML 4 p. 1589, separates the maximum-likelihood clock code, where
calibration ages are fixed data, from MCMCTREE's Bayesian soft bounds or
other calibration distributions. The draft addresses the likelihood side
using a law for survey outcomes at a candidate time scale. Yang and
Rannala 2006, pp. 220–223, analyze the time/rate confounding that persists
as sequence data grow and use a Bayesian soft-bound framework.
[PAML 4](https://doi.org/10.1093/molbev/msm088) ·
[Yang and Rannala](https://doi.org/10.1093/molbev/msj024)

Cutler, Methods and Eq. (3), pp. 1648–1650, uses a maximum likelihood
criterion with an overdispersed molecular clock. Fossil bounds restrict the
feasible dates, including constraints from reassigned fossils. Marshall,
pp. 728–733, uses a fixed relative-time ultrametric tree with multiple
oldest finds, identifies the calibrating lineage with greatest relative
coverage and applies a range-based upper confidence bound. Strauss and
Sadler, pp. 411–427, derive confidence limits for endpoints of fossil ranges.
The draft uses independently registered recoveries at specified rates,
oldest finds reported in intervals, and data from surveys with no finds.
[Cutler](https://doi.org/10.1093/oxfordjournals.molbev.a026264) ·
[Marshall](https://doi.org/10.1086/587523) ·
[Strauss and Sadler](https://doi.org/10.1007/BF00897326)

Wilkinson et al., Methods pp. 18–20 and 24–25, combine a stochastic recovery
model applied to stratigraphic fossil counts and a molecular substitution
model through a Bayesian hierarchy. Tao et al., Methods pp. 282–284 and
Fig. 2, draw dates from uncertainty distributions and convert them to
effective bounds in RelTime. That method is a non-Bayesian dating procedure
using the calibrated ranges. Waddell's 2008 preprint, §§2–3, explores soft
fossil contributions in a penalized fit of molecular trees. These are
related treatments of fossil uncertainty with observation models and
estimators different from the oldest-cell profile and gamma bound here.
[Wilkinson et al.](https://doi.org/10.1093/sysbio/syq054) ·
[Tao et al.](https://doi.org/10.1093/molbev/msz236) ·
[Waddell preprint](https://arxiv.org/abs/0812.5114)

The exact-ID all-state PR search returned no earlier PR. Repository searches
for fossil survey likelihoods, coarsened ages, Marshall's fossil scaling,
and RelTime were also checked. The new argument assumes a fixed relative
tree shape and a prespecified registry. Unknown recovery rates, uncertain
fossil assignments and joint estimation of relative ages remain open.
