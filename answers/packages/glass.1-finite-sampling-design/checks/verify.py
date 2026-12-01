"""Independent exact checks.  Run with Python's standard library only.

The main evaluator propagates polynomial coefficients and convolves loci.
The oracle instead enumerates all ordered within-colour merger paths,
uses the distinct-rate divided-difference formula for their waiting times,
and then runs a joint-locus first-event recursion.  No random simulation.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import json
from pathlib import Path

from glass import (add, backward_family, death, equal_population_error, error_probability,
                   evaluate, forward_spectrum, propagate, rate, root_distribution, spectrum)


def path_kernel(start, x):
    result = {}

    def visit(state, rates, weight):
        # The coefficient of exp(-q_j t) in a hypoexponential path occupancy.
        value = Q(0)
        for j, r in enumerate(rates):
            denom = 1
            for k, u in enumerate(rates):
                if j != k:
                    denom *= u-r
            value += x**r / denom
        result[state] = result.get(state, Q(0)) + weight*value
        for i, n in enumerate(state):
            if n > 1:
                child = state[:i] + (n-1,) + state[i+1:]
                visit(child, rates + (rate(sum(child)),), weight*rate(n))
    visit(start, (rate(sum(start)),), Q(1))
    return result


def oracle_root_law(counts, branches):
    a,b,c = counts
    xa,xb,xc,xab = branches
    da,db,dc = [path_kernel((n,), x) for n,x in zip(counts,(xa,xb,xc))]
    out = {}
    for (i,), va in da.items():
        for (j,), vb in db.items():
            for (u,v), w in path_kernel((i,j),xab).items():
                for (k,), vc in dc.items():
                    s = (u,v,k)
                    out[s] = out.get(s,Q(0)) + va*vb*vc*w
    return out


@lru_cache(None)
def joint_error(states):
    numerator = Q(sum(c*(a+b) for a,b,c in states))
    denominator = sum(rate(sum(s)) for s in states)
    for ell, state in enumerate(states):
        for j,n in enumerate(state):
            if n > 1:
                child = state[:j] + (n-1,) + state[j+1:]
                next_states = states[:ell] + (child,) + states[ell+1:]
                numerator += rate(n)*joint_error(next_states)
    return numerator/denominator


def oracle_error(designs, branches):
    laws = [oracle_root_law(d,b) for d,b in zip(designs,branches)]
    answer = Q(0)
    for states in product(*(tuple(law) for law in laws)):
        weight = Q(1)
        for law,state in zip(laws,states):
            weight *= law[state]
        answer += weight*joint_error(states)
    return answer


def coefficient_certificate(initial,caps):
    law = propagate(initial,caps)
    for state,p in law.items():
        assert sum(p.values()) == initial.get(state,Q(0))
        incoming = {}
        for j,n in enumerate(state):
            if n < caps[j]:
                parent = state[:j] + (n+1,) + state[j+1:]
                incoming = add(incoming,law[parent],Q(rate(n+1)))
        residual = {r:(rate(sum(state))-r)*a for r,a in p.items()}
        assert {r:a for r,a in residual.items() if a} == incoming
    return len(law)


def main():
    branch_sets = [tuple(map(Q,b)) for b in
        [(Q(1,2),Q(1,2),Q(1,4),Q(1,2)),
         (Q(4,5),Q(4,5),Q(2,5),Q(1,2)),
         (Q(2,3),Q(3,5),Q(1,3),Q(4,5))]]
    certificate_states = 0
    path_cases = 0
    for colours in (1,2,3):
        for caps in product(range(1,4),repeat=colours):
            initial = {caps:Q(1)}
            certificate_states += coefficient_certificate(initial,caps)
            for x in (Q(1,3),Q(1,2),Q(4,5),Q(1)):
                expected = path_kernel(caps,x)
                actual = {s:evaluate(p,x) for s,p in propagate(initial,caps).items()}
                assert actual == expected
                path_cases += 1
    design_cases = 0
    backward_states = 0
    for caps in product(range(1,4),repeat=3):
        family = backward_family(caps)
        for state,(survival,good,bad) in family.items():
            assert sum(survival.values()) == 1
            assert sum(good.values()) == state[0]*state[1]
            assert sum(bad.values()) == state[2]*(state[0]+state[1])
            assert add(good,bad) == {r:r*v for r,v in survival.items() if v}
            expected = forward_spectrum(state,{state:Q(1)})
            assert (survival,bad) == expected
            backward_states += 1
    pool = [(1,1,1),(2,1,1),(1,2,2),(2,2,2),(3,1,2)]
    for loci in (1,2,3):
        for designs in product(pool[:4 if loci==3 else 5],repeat=loci):
            branches = [branch_sets[i % 3] for i in range(loci)]
            expected = oracle_error(designs,branches)
            actual = error_probability(designs,branches)
            assert actual == expected, (designs,actual,expected)
            assert 0 <= actual <= 1
            design_cases += 1
    for loci in range(1,15):
        for y in (Q(1,5),Q(1,2),Q(4,5),Q(1)):
            assert equal_population_error([(1,1,1)]*loci,Q(2,3),y) == Q(2,3)*y**loci
    for m in range(1,25):
        assert 1-joint_error(((1,1,m),)) == Q(2,3*(m+1))
    examples = {
        'shallow': str(equal_population_error([(2,2,2)],Q(4,5),Q(1,2))),
        'deeper': str(equal_population_error([(2,2,2)],Q(1,2),Q(1,2))),
        'two_loci': str(equal_population_error([(1,1,1)]*2,Q(1,2),Q(1,2))) }
    assert examples == {'shallow':'6641/45000','deeper':'1247/5760','two_loci':'1/6'}
    result = {'coefficient_states':certificate_states,'independent_path_cases':path_cases,
              'backward_certificate_states':backward_states,
              'independent_multilocus_cases':design_cases,
              'one_allele_cases':56,'outgroup_cases':24,'exact_examples':examples,
              'joint_oracle_cache_states':joint_error.cache_info().currsize}
    print(json.dumps(result,indent=2))
    Path(__file__).with_name('results.json').write_text(json.dumps(result,indent=2)+'\n')


if __name__ == '__main__':
    main()
