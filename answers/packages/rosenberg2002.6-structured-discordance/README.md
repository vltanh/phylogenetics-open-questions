# Inferring gene exchange from concordance and attributing discordant gene trees

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formalization map](docs/FORMALIZATION.md) · [Verification](checks/VERIFICATION.md) · [Local checks](SUBMISSION.md)

**Claimed** for [rosenberg2002.6](../../../questions/rosenberg2002.6.json). The model combines exchange, lineage sorting, mistaken orthology and finite-sequence calls. A discordant report can have several explanations at once. Marked joint probabilities give posteriors for overlapping events or for a specified partition. The observations identify a set of possible rates and posteriors. Which of them are unique depends on the biology and observation design.

## Exchange during an ancestral interval

A finite chain represents lineages, populations, coalescences and event flags. An independent exponential clock ends the interval at a known rate. Across strata only this stopping rate varies. In models with `d` and `d'` states, agreement at any `d+d'-1` distinct positive stopping rates decides equality of the whole curve. The same test on marked scores compares defined conditional probabilities when denominators agree.

For a rooted triplet, the lineage of A starts in the population of B, can switch to the population of C at rate `a` and can return at rate `b`. Coalescence with the current partner occurs at rate `c`. At closure, unresolved lineages enter a common population. With a common unknown copy error and a symmetric call channel, scalar concordance at five distinct positive stopping rates identifies the pair `(a,b)` exactly when the effective contrast is positive, `a > 0` and `a ≠ 2b`. In this case the data determine `c` as well. Any four prescribed rates can admit different regular models. The feasible posterior vectors for the priority order copy, exchange, sorting and mutation form an explicit line segment.

The following calculation uses exact population frequencies in the regular rational case. Run it from this package.

```sh
(cd checks && python3 -B - <<'PY'
from fractions import Fraction as F
from clocks import infer_triplet, calibration, attribution

p = [F(7,16), F(37,90), F(19,48), F(27,70), F(109,288)]
theta = infer_triplet(range(1,6), p)
lo, hi = calibration(*theta[3:])
print("Coalescence and backward exchange rates", theta[:3])
for rho in (lo, hi):
    print("Posterior at stopping rate 1", attribution(theta, 1, rho))
PY
)
```

## Other sources of information

* For one population with supplied true laws on clean routes, bounds on wrong copies and wrong calls give a sharp exchange-fraction interval and linear programs for attribution. A fraction requires a temporal model to be interpreted as a rate.
* A fixed exchange route with invariant conditional calls admits an increment-ratio estimator from three equally spaced exposure levels. Two levels can be insufficient even when the starting sample has no misassignment.
* For independent potential opportunities, a conditional history kernel allows actual transfers and copy choices to depend on the full pattern. Grouped subset products classify observational equivalence at all exposures. Visible distinct interactions give recovery up to relabelling. Independently controlled exposures permit adaptive identification of the active rates.

The paper gives observation assumptions and deterministic stability under simultaneous probability bands. An arbitrary set of loci need not supply comparable exposure strata. A single uncalibrated concordance fraction cannot recover unrestricted migration rates or separate unrestricted error mechanisms.

The mathematical review is AI assisted. Lean, verified Con-Ron and NanoDa check the formal statements. The [verification record](checks/VERIFICATION.md) describes the independent numerical checks.
