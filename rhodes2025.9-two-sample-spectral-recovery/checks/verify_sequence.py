#!/usr/bin/env python3
"""Exact independent checks of the sequence statistic and endpoint recurrence.

No Lean invocation. Finite checks do not prove the arbitrary-size theorems.
The endpoint expansion below is flat (one omitted denominator at a time),
independent of the recursive clearing construction in the Lean source.
"""
from fractions import Fraction as Q
from itertools import product
import json
from math import prod


def match_score(equal):
    return Q(1) if equal else Q(-1, 3)


def pair_probability(z, a, b):
    return (1 + 3*z)/16 if a == b else (1-z)/16


def linked_checks():
    kernels = words = moments = 0
    contrasts = [Q(0), Q(1, 7), Q(2, 5), Q(3, 4), Q(1)]
    for z in contrasts:
        cells = {(a,b): pair_probability(z,a,b)
                 for a in range(4) for b in range(4)}
        assert sum(cells.values()) == 1
        assert all(p >= 0 for p in cells.values())
        q = sum(p for (a,b),p in cells.items() if a == b)
        assert q == (1+3*z)/4
        kernels += 1
        for k in range(8):
            value = Q(0)
            for w in product([False, True], repeat=k):
                p = prod(q if b else 1-q for b in w)
                score = prod(match_score(b) for b in w)
                assert abs(score) <= 1
                value += p*score
                words += 1
            assert value == z**k
            moments += 1
    # Integrate the literal linked law over a nontrivial finite genealogy law.
    mixing = [(Q(1,5), Q(1,4)), (Q(2,5), Q(2,3)), (Q(2,5), Q(4,5))]
    for k in range(8):
        observation = Q(0)
        for w in product([False, True], repeat=k):
            p = sum(weight * prod((1+3*z)/4 if b else 3*(1-z)/4 for b in w)
                    for weight,z in mixing)
            observation += p*prod(match_score(b) for b in w)
        assert observation == sum(weight*z**k for weight,z in mixing)
    return {"jc_pair_kernels": kernels, "linked_pattern_checks": words,
            "conditional_moments": moments, "mixed_linked_moments": 8}


def chain_profile(nodes, rates):
    """Actual pair coalescent with finite population boundaries and a stem.

    nu=1, nodes=e^(-age), positive integer rates. Propagate the literal survival
    mass between boundaries. Return (rate,left coefficient,node,right,node).
    """
    assert nodes[0] == 1 and len(nodes) == len(rates)
    assert len(set(rates)) == len(rates)
    mass = Q(1)
    pieces = []
    for i, (x, rate) in enumerate(zip(nodes, rates)):
        assert rate > 0 and x > 0
        amplitude = rate * mass / x**rate
        if i+1 < len(nodes):
            y = nodes[i+1]
            assert 0 < y < x
            right = amplitude * y**rate
            pieces.append((Q(rate), amplitude*x**rate, x, right, y))
            mass *= (y/x)**rate
        else:
            pieces.append((Q(rate), amplitude*x**rate, x, Q(0), Q(1)))
    assert sample(pieces,0) == 1
    return pieces


def sample(pieces, k):
    return sum((a*x**k-c*y**k)/(k+rate) for rate,a,x,c,y in pieces)


def negate(pieces):
    return [(r,-a,x,-c,y) for r,a,x,c,y in pieces]


def cleared_value(pieces, k):
    return prod(k+r for r,*_ in pieces) * sample(pieces,k)


def flat_endpoint_value(pieces, k):
    terms = []
    for i, (r,a,x,c,y) in enumerate(pieces):
        omitted = prod(k+q[0] for j,q in enumerate(pieces) if i != j)
        terms.extend([a*x**k*omitted, -c*y**k*omitted])
    return sum(terms)


def endpoint_checks():
    profiles = [
        chain_profile([Q(1)], [1]),
        chain_profile([Q(1)], [3]),
        chain_profile([Q(1),Q(1,2)], [1,2]),
        chain_profile([Q(1),Q(3,4)], [3,1]),
        chain_profile([Q(1),Q(3,4),Q(1,2)], [1,3,2]),
        chain_profile([Q(1),Q(2,3),Q(1,3)], [2,1,4]),
    ]
    combinations = [(profiles[i],profiles[j]) for i,j in
                    [(0,1),(0,2),(2,3),(2,4),(4,5),(5,5)]]
    samples_checked = recurrences = 0
    max_order = 0
    for p,q in combinations:
        pieces = p + negate(q)
        M = len(pieces)
        B = max(len(p),len(q))
        nodes = [node for _,_,x,_,y in pieces for node in (x,y)]
        factors = [x for x in nodes for _ in range(M)]
        R = len(factors)
        assert R == 2*M*M <= 8*B*B
        max_order = max(max_order,R)
        values = []
        for k in range(R+6):
            denominator = prod(k+r for r,*_ in pieces)
            assert denominator > 0
            v = cleared_value(pieces,k)
            assert v == flat_endpoint_value(pieces,k)
            values.append(v)
            samples_checked += 1
        # Apply the actual commuting forward filters to the cleared samples.
        for x in factors:
            values = [b-x*a for a,b in zip(values,values[1:])]
        assert all(v == 0 for v in values)
        recurrences += 1
    # Empty, duplicate-rate, duplicate-node and zero-node algebraic boundaries.
    special = [(Q(2),Q(3),Q(0),Q(1),Q(1,2)),
               (Q(2),Q(1),Q(1,2),Q(3),Q(0))]
    assert all(sample(special,k) == 0 for k in range(20))
    assert sample([],0) == cleared_value([],0) == flat_endpoint_value([],0) == 0
    return {"physical_chain_profiles": len(profiles),
            "compared_profile_pairs": len(combinations),
            "exact_clearing_samples": samples_checked,
            "annihilator_checks": recurrences,
            "largest_checked_recurrence_order": max_order,
            "algebraic_boundary_cases": 2}


def main():
    report = linked_checks() | endpoint_checks()
    report["arithmetic"] = "exact rational"
    report["Lean_compilation"] = "not performed"
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
