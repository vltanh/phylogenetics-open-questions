"""Deterministic finite checks, independent of Lean elaboration.

Runs local scaffold and guard checks, exact canonical/reduction arithmetic,
random arbitrary-code repair tests, and real-DAG switching score checks.
"""
from fractions import Fraction
from itertools import product
from pathlib import Path
import json
import random
import dag_audit
from reduction import (ANCHORS, canonical, decode, displays, guards, half_order,
                       network_score, optimum, order_score, port_triplet, refine,
                       total, triplet_instance)


def random_term(labels, rng):
    if len(labels) == 1:
        return ('L',labels[0])
    labels = list(labels)
    rng.shuffle(labels)
    k = rng.randrange(1,len(labels))
    if rng.randrange(2):
        return ('T',random_term(labels[:k],rng),random_term(labels[k:],rng))
    branches = []
    for label in labels[:k]:
        if branches and rng.randrange(2):
            rng.choice(branches).append(label)
        else:
            branches.append([label])
    children = [random_term(block,rng) for block in branches]
    cut = rng.randrange(len(children)+1)
    return ('R',tuple(children[:cut]),tuple(children[cut:]),random_term(labels[k:],rng))


def verify():
    rng = random.Random(20261130)
    ports = [None]+list(product((False,True),range(4)))
    def compatible(a,b,c):
        return a == b == c or port_triplet(a,b,c)
    scaffold_cases = 0
    for a,b,c,z in product(ports,repeat=4):
        if all((compatible(a,b,z),compatible(a,z,c),compatible(b,z,a),compatible(c,z,b))):
            assert all((compatible(a,b,c),compatible(c,z,a),compatible(b,z,c)))
            if len({a,b,c,z}) > 1:
                assert len({a,b,c,z}) == 4
                assert z is None and a[0] == b[0] != c[0] and a[1] < b[1]
            scaffold_cases += 1
    guard_cases = 0
    for s in (False,True):
        for i,j in product(range(4),repeat=2):
            if i >= j:
                continue
            for v in ports:
                guarded = port_triplet(v,(s,j),(s,i)) and port_triplet((s,j),None,v)
                expected = v is not None and v[0] == s and i < v[1] < j
                assert guarded == expected
                guard_cases += 1
    canonical_cases = arbitrary_cases = graph_cases = optimum_cases = 0
    for n in range(7):
        for sample in range(80):
            W = [[Fraction(0) if u == v else Fraction(rng.randrange(4),rng.randrange(1,5))
                  for v in range(n)] for u in range(n)]
            mass = total(W)
            trips = triplet_instance(W)
            assert sum((w for _,w in trips),Fraction(0)) == 9*mass
            ranks = [rng.randrange(4) for _ in range(n)]
            code = canonical(ranks)
            assert len(set(code.values())) == n+4
            assert all(displays(code,*t) for t in ANCHORS)
            assert all(guards(code,v) == 2 for v in range(n))
            assert network_score(W,code) == 8*mass+order_score(W,ranks)
            assert len(set(refine(ranks))) == n
            assert order_score(W,refine(ranks)) >= order_score(W,ranks)
            direct = sum((w for t,w in trips if displays(code,*t)),Fraction(0))
            assert direct == network_score(W,code)
            canonical_cases += 1
            for _ in range(5):
                height = rng.randrange(5)
                arbitrary = {v:tuple(rng.choice(ports) for _ in range(height)) for v in range(n+4)}
                decoded = decode(arbitrary,n)
                assert len(set(decoded)) == n
                assert network_score(W,arbitrary) <= 8*mass+order_score(W,decoded)
                arbitrary_cases += 1
            if n <= 5 and sample < 8:
                opt = optimum(W)
                chosen = half_order(W)
                assert mass <= 2*opt
                assert 8*mass+opt <= 17*opt
                assert Fraction(17,18)*(8*mass+opt) <= network_score(W,canonical(chosen))
                optimum_cases += 1
            if sample < 15:
                term = random_term(list(range(n+4)),rng)
                _,arcs,leaves = dag_audit.expand(term)
                actual = dag_audit.displayed(arcs,leaves)
                address = dag_audit.addresses(term)
                actual_score = sum((w for (x,y,z),w in trips
                                    if dag_audit.triple(x,y,z) in actual),Fraction(0))
                assert actual_score == network_score(W,address)
                decoded = decode(address,n)
                assert actual_score <= 8*mass+order_score(W,decoded)
                graph_cases += 1
    result = {
        'seed':20261130,
        'local_port_quadruples':len(ports)**4,
        'satisfying_local_scaffolds':scaffold_cases,
        'guard_equivalences':guard_cases,
        'canonical_and_weight_instances':canonical_cases,
        'arbitrary_code_repairs':arbitrary_cases,
        'exact_MAS_optimum_checks':optimum_cases,
        'actual_DAG_switching_score_repairs':graph_cases,
        'lean_compiled':False,
        'status':'all finite checks passed; not a substitute for uniform proofs',
    }
    path = Path(__file__).with_name('verification.json')
    path.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    verify()
