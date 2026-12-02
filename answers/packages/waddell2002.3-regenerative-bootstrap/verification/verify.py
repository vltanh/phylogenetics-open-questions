"""Independent state sums and signed-monomial integration checks."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import prod
from pathlib import Path
from random import Random

from bootstrap import BootstrapCache, build_product, copy_factor, mixture, read_spec, rising


def direct_state_sum(tree, site, pi, f):
    """Sum ancestral character assignments without using the copy-component code."""
    internal = sorted({v for edge in tree.edges for v in edge} - set(tree.leaves))
    root = internal[0]
    observed = dict(zip(tree.leaves, site))
    # The fixture edges are rooted away from this internal vertex.
    assert {v for _, v in tree.edges} == set(internal + list(tree.leaves)) - {root}
    likelihood = F(0)
    for hidden in product(range(len(pi)), repeat=len(internal)):
        state = observed | dict(zip(internal, hidden))
        conditional = pi[state[root]]
        for (u,v), edge_f in zip(tree.edges, f):
            conditional *= edge_f * (state[u] == state[v]) + (1-edge_f) * pi[state[v]]
        likelihood += conditional
    return likelihood


def signed_site_polynomial(tree, site, pi):
    """Möbius inversion of direct state sums at the cube vertices."""
    points = list(product((0,1), repeat=len(tree.edges)))
    values = {p: direct_state_sum(tree, site, pi, p) for p in points}
    coeffs = {}
    for mask in points:
        coeffs[mask] = sum(
            (-1) ** (sum(mask)-sum(p)) * values[p]
            for p in points if all(a <= b for a,b in zip(p,mask))
        )
    return {k:v for k,v in coeffs.items() if v}


def integrate_signed_product(tree, sites, monomials, moment=False):
    polys = [monomials[site] for site in sites]
    answer = F(0)
    for terms in product(*(p.items() for p in polys)):
        powers = [sum(v) for v in zip(*(c for c,_ in terms))]
        if moment:
            powers[0] += 1
        moments = [rising(a,c)/rising(a+b,c) for (a,b),c in zip(tree.beta_shapes,powers)]
        answer += prod(w for _,w in terms) * prod(moments)
    return answer


def verify_model(trees, pi, sites):
    states = 0
    integrals = 0
    for tree in trees:
        factors = {site: copy_factor(tree, site, pi) for site in sites}
        monomials = {site: signed_site_polynomial(tree, site, pi) for site in sites}
        for site in sites:
            for f in (tuple(F(i+1,7) for i in range(len(tree.edges))),
                      tuple(F(len(tree.edges)-i,7) for i in range(len(tree.edges)))):
                expanded = sum(value*prod(f_j if z_j else 1-f_j for f_j,z_j in zip(f,c))
                               for c,value in factors[site].items())
                assert expanded == direct_state_sum(tree, site, pi, f)
                states += 1
        for m in range(1,4):
            for word in combinations_with_replacement(sites,m):
                coef = build_product(factors,Counter(word))
                masses = mixture(tree,coef,m)
                evidence = sum(masses.values()) / tree.prior_weight
                assert evidence == integrate_signed_product(tree,word,monomials)
                a,b = tree.beta_shapes[0]
                moment = sum(w*(a+c[0])/(a+b+m) for c,w in masses.items()) / tree.prior_weight
                assert moment == integrate_signed_product(tree,word,monomials,moment=True)
                integrals += 2
    return states, integrals


def verify_replacement(trees,pi,sites):
    rng = Random(311934)
    cache = BootstrapCache(trees,pi,Counter(rng.choice(sites) for _ in range(3)),sites)
    count = 0
    for _ in range(30):
        previous = cache.counts
        new = Counter(rng.choice(sites) for _ in range(3))
        direct_swaps = sum(abs(new[x]-previous[x]) for x in set(sites)) // 2
        assert cache.replace_multiset(new) == direct_swaps
        for factors,cached in zip(cache.site_factors,cache.products):
            assert build_product(factors,new) == cached
            count += 1
    return count


def verify_change_bound():
    # Draw independently from three observed positions, two with the same pattern.
    checked = 0
    for sites in ([0,0,0], [0,0,1], [0,1,2]):
        d = len(set(sites))
        for m in range(1,5):
            dist = Counter(tuple(word.count(i) for i in range(d))
                           for word in product(sites,repeat=m))
            mean = sum(F(a*b,3**(2*m))*sum(abs(i-j) for i,j in zip(x,y))/2
                       for x,a in dist.items() for y,b in dist.items())
            assert mean <= m and mean**2 <= F(m*(d-1),2)
            checked += 1
    return checked


if __name__ == "__main__":
    fixture = Path(__file__).with_name("quartet.json")
    trees,pi,sites = read_spec(fixture)
    num_states,num_integrals = verify_model(trees,pi,sites)
    print(num_states,"direct ancestral-state likelihood checks")
    print(num_integrals,"exact evidence and branch-moment integrals")
    print(verify_replacement(trees,pi,sites),"exact cached-versus-rebuilt products")
    print(verify_change_bound(),"exact bootstrap-distance moments")
