"""Exact conditional missing-data Gelfand--Ghosh calculation.

Probability arithmetic uses Fraction when Fraction inputs are supplied. Only
the final logarithms use floating point. The supplied posterior is a finite
weighted distribution; no MCMC convergence or posterior quadrature is assumed.
"""
from __future__ import annotations

from fractions import Fraction as F
from itertools import product
from math import log
from typing import Iterable


def h(x):
    """Continuous extension of x log(x) at zero."""
    if x < 0:
        raise ValueError("negative count")
    return 0.0 if x == 0 else float(x) * log(float(x))


def subsets(mask: int):
    """All submasks, including empty and the input itself."""
    s = mask
    while True:
        yield s
        if s == 0:
            return
        s = (s - 1) & mask


def check_probabilities(p):
    if any(x < 0 for x in p) or sum(p) != 1:
        raise ValueError("expected nonnegative probabilities summing exactly to one")


def prune(tree, root_prob, evidence, counted=None, permitted=None):
    """Ordinary finite-state pruning, optionally restricting counted tips.

    A leaf is its taxon name. An internal node is (left, Pleft, right,
    Pright), where each matrix row is a transition distribution. Evidence
    maps taxon names to allowed-state bitmasks. Absent evidence is unrestricted.
    `counted` chooses tips whose state-presence set is measured; uncounted
    tips are marginalized. Empty counted sets are allowed and give bin zero.
    """
    k = len(root_prob)
    whole = (1 << k) - 1
    if permitted is None:
        permitted = whole
    if counted is None:
        counted = set(taxa(tree))

    def rec(t):
        if isinstance(t, str):
            allowed = evidence.get(t, whole)
            if t in counted:
                allowed &= permitted
            return [F(bool(allowed & (1 << a))) for a in range(k)]
        left, pl, right, pr = t
        vl, vr = rec(left), rec(right)
        return [sum(pl[a][b] * vl[b] for b in range(k)) *
                sum(pr[a][b] * vr[b] for b in range(k)) for a in range(k)]

    v = rec(tree)
    return sum(root_prob[a] * v[a] for a in range(k))


def taxa(tree):
    if isinstance(tree, str):
        return [tree]
    return taxa(tree[0]) + taxa(tree[2])


def presence_probabilities(tree, root_prob, evidence=None, counted=None):
    """All exact presence-set probabilities by subset inversion.

    At most 2**k ordinary pruning evaluations, independent of taxon count.
    The subtraction recurrence costs O(3**k) arithmetic operations; with
    DNA k=4 it is a fixed-size calculation. This version avoids enumerating
    assignments to missing tips.
    """
    evidence = {} if evidence is None else evidence
    k = len(root_prob)
    if len(set(taxa(tree))) != len(taxa(tree)):
        raise ValueError("taxon names must be unique")
    f = [prune(tree, root_prob, evidence, counted, r) for r in range(1 << k)]
    z = f[-1]  # The unrestricted counted-tip set is the observed likelihood.
    if z <= 0:
        raise ValueError("the observed site has zero likelihood")
    exact = [F(0)] * (1 << k)
    for s in sorted(range(1 << k), key=int.bit_count):
        exact[s] = f[s] - sum(exact[u] for u in subsets(s) if u != s)
    ans = [x / z for x in exact]
    check_probabilities(ans)
    return ans


def poisson_binomial(probs):
    """Coefficients of product_s ((1-p_s)+p_s z), in O(n**2) time."""
    d = [F(1)]
    for p in probs:
        if not 0 <= p <= 1:
            raise ValueError("Bernoulli probability outside [0,1]")
        nxt = [F(0)] * (len(d) + 1)
        for k, mass in enumerate(d):
            nxt[k] += (1-p) * mass
            nxt[k+1] += p * mass
        d = nxt
    return d


def conditional_moments(site_probs, epsilon=F(0)):
    """Mean bin counts and E sum_j h(N_j+epsilon).

    Site independence is conditional on ONE parameter/tree draw. The code
    does not assume independence of the counts in different bins.
    """
    if epsilon < 0:
        raise ValueError("negative pseudocount")
    if not site_probs:
        raise ValueError("at least one site is required")
    b = len(site_probs[0])
    for p in site_probs:
        if len(p) != b:
            raise ValueError("inconsistent bin counts")
        check_probabilities(p)
    mean = [sum(p[j] for p in site_probs) for j in range(b)]
    entropy = 0.0
    for j in range(b):
        d = poisson_binomial([p[j] for p in site_probs])
        entropy += sum(float(v) * h(k+epsilon) for k, v in enumerate(d))
    return mean, entropy


def mixture_moments(weights, draws, epsilon=F(0)):
    """Integrate AFTER conditional count distributions have been evaluated."""
    check_probabilities(weights)
    if len(weights) != len(draws) or not weights:
        raise ValueError("one nonempty draw per posterior weight required")
    values = [conditional_moments(x, epsilon) for x in draws]
    b = len(values[0][0])
    mean = [sum(w * v[0][j] for w, v in zip(weights, values)) for j in range(b)]
    entropy = sum(float(w) * v[1] for w, v in zip(weights, values))
    return mean, entropy


def optimize(pred_mean, pred_entropy, obs_mean, obs_entropy,
             phi=F(1), epsilon=F(0), scale=2):
    """Minimize expected categorical deviance over a common reference.

    Raw convention: epsilon=0, scale=2.
    Phycas convention: B bins, epsilon=1/B, scale=2*n/(n+1).
    """
    if phi <= 0 or epsilon < 0 or scale <= 0:
        raise ValueError("positive phi/scale and nonnegative epsilon required")
    if len(pred_mean) != len(obs_mean) or sum(pred_mean) != sum(obs_mean):
        raise ValueError("predictive and observed counts must have equal totals")
    if any(x < 0 for x in pred_mean + obs_mean):
        raise ValueError("negative mean count")
    action = [(u+phi*v)/(1+phi) for u, v in zip(pred_mean, obs_mean)]
    hp = sum(h(x+epsilon) for x in pred_mean)
    ho = sum(h(x+epsilon) for x in obs_mean)
    ha = sum(h(x+epsilon) for x in action)
    predictive_penalty = float(scale) * (pred_entropy-hp)
    completion_penalty = float(scale*phi) * (obs_entropy-ho)
    mean_mismatch = float(scale) * (hp+float(phi)*ho-float(1+phi)*ha)
    fractional_score = predictive_penalty + mean_mismatch
    return {
        "action": action,
        "score": fractional_score+completion_penalty,
        "fractional_score": fractional_score,
        "predictive_penalty": predictive_penalty,
        "completion_penalty": completion_penalty,
        "mean_mismatch": mean_mismatch,
    }


def augmented_score(weights, predictive_draws, completion_draws,
                    phi=F(1), epsilon=F(0), scale=2):
    """Expected completion loss; this can depend on unobserved extrapolation."""
    pm, pe = mixture_moments(weights, predictive_draws, epsilon)
    om, oe = mixture_moments(weights, completion_draws, epsilon)
    return optimize(pm, pe, om, oe, phi, epsilon, scale)


def masked_score(weights, predictive_draws, observed_bins,
                 phi=F(1), epsilon=F(0), scale=2):
    """One fixed-mask stratum. Sum strata for the full masked criterion.

    `predictive_draws` uses the same observed tip mask as `observed_bins`.
    `observed_bins` are the actual nucleotide-presence bin indices.
    All-missing strata should be omitted (or use only the single empty bin,
    for which raw and pseudocount criteria are identically zero).
    """
    pm, pe = mixture_moments(weights, predictive_draws, epsilon)
    y = [F(observed_bins.count(j)) for j in range(len(pm))]
    ye = sum(h(v+epsilon) for v in y)
    return optimize(pm, pe, y, ye, phi, epsilon, scale)


def phylogenetic_score(weights, models, observations, *, masked=False,
                      convention="raw", phi=F(1)):
    """End-to-end score for fixed/ignorable missingness and finite posterior draws.

    `models` contains (tree, root_prob) pairs. `observations` contains one
    taxon-to-state-bitmask mapping per site. A missing entry or full mask
    means missing; a singleton means observed; augmentation also accepts
    general ambiguity sets. The masked criterion requires singleton/full
    evidence, because informative ambiguity needs a specified coarsening law.
    Posterior weights must already condition on the entire observed alignment.

    All draws must have the same alphabet and named tips. Per-site parameters
    and dependence conditional on a draw require lower-level probability
    tables or a different conditional count algorithm, respectively.
    """
    check_probabilities(weights)
    if not models or len(weights) != len(models) or not observations:
        raise ValueError("nonempty models, matching weights and sites required")
    if convention not in ("raw", "phycas"):
        raise ValueError("convention must be raw or phycas")
    k = len(models[0][1])
    whole = (1 << k)-1
    names = set(taxa(models[0][0]))
    for tree, root in models:
        if len(root) != k or set(taxa(tree)) != names:
            raise ValueError("all posterior trees must have the same taxa/alphabet")
        check_probabilities(root)
    for site in observations:
        if not set(site) <= names or any(not 0 < v <= whole for v in site.values()):
            raise ValueError("invalid evidence mask or unknown taxon")

    groups = {}
    if masked:
        for site in observations:
            if any(v != whole and v.bit_count() != 1 for v in site.values()):
                raise ValueError("masked score needs known nucleotides or missing cells")
            mask = frozenset(a for a in names if site.get(a, whole) != whole)
            if mask:  # A wholly missing stratum has exactly zero loss.
                groups.setdefault(mask, []).append(site)
    else:
        groups[None] = observations

    strata = []
    for mask, sites in groups.items():
        n, b = len(sites), whole
        epsilon = F(1,b) if convention == "phycas" else F(0)
        scale = F(2*n,n+1) if convention == "phycas" else F(2)
        pm, om = [F(0)]*b, [F(0)]*b
        pe, oe = 0.0, 0.0
        observed_bins = []
        if masked:
            for site in sites:
                state_set = 0
                for a in mask:
                    state_set |= site[a]
                observed_bins.append(state_set-1)
            om = [F(observed_bins.count(j)) for j in range(b)]
            oe = sum(h(v+epsilon) for v in om)
        for weight, (tree, root) in zip(weights, models):
            pred = presence_probabilities(tree, root, counted=mask)[1:]
            mean, ent = conditional_moments([pred]*n, epsilon)
            pm = [u+weight*v for u,v in zip(pm,mean)]
            pe += float(weight)*ent
            if not masked:
                completed = [presence_probabilities(tree,root,site)[1:] for site in sites]
                mean, ent = conditional_moments(completed,epsilon)
                om = [u+weight*v for u,v in zip(om,mean)]
                oe += float(weight)*ent
        result = optimize(pm,pe,om,oe,phi,epsilon,scale)
        result.update({"sites":n,"observed_tips":sorted(mask) if mask else None})
        strata.append(result)
    return {"score":sum(s["score"] for s in strata),
            "fractional_score":sum(s["fractional_score"] for s in strata),
            "completion_penalty":sum(s["completion_penalty"] for s in strata),
            "strata":strata,"masked":masked,"convention":convention}


def equal_input(k, fidelity):
    """A reversible transition matrix with uniform stationary law.

    0<=fidelity<=1, P=fidelity I+(1-fidelity) 11'/k. Strict interior
    fidelities correspond to finite positive JC/CFN branch lengths.
    """
    if not 0 <= fidelity <= 1:
        raise ValueError("invalid fidelity")
    return [[fidelity*int(i==j)+(1-fidelity)/k for j in range(k)] for i in range(k)]


def two_taxon_example(fidelity, observations, k=4, epsilon=F(0), scale=2):
    """A finite positive JC/CFN tree, for demonstrations and audit checks."""
    root = [F(1,k)]*k
    # Two equal positive branches with user-supplied fidelity.
    p = equal_input(k, fidelity)
    tree = ("a",p,"b",p)
    full = presence_probabilities(tree,root)
    selected = list(range(1,1<<k))
    predictive = [[full[j] for j in selected] for _ in observations]
    completion = []
    for d in observations:
        q = presence_probabilities(tree,root,d)
        completion.append([q[j] for j in selected])
    return augmented_score([F(1)],[predictive],[completion],epsilon=epsilon,scale=scale)


if __name__ == "__main__":
    import json
    observations = [{"a":1},{"b":2},{"a":1,"b":2}]
    result = two_taxon_example(F(3,4), observations, epsilon=F(1,15),scale=F(3,2))
    print(json.dumps({k:[str(x) for x in v] if isinstance(v,list) else v
                     for k,v in result.items()},indent=2))
