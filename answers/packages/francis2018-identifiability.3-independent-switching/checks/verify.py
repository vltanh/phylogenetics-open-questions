#!/usr/bin/env python3
"""Independent exact-rational checks; no Lean executable is invoked.

Uses only Python's standard library. These examples test the mathematical semantics,
not Lean elaboration or a universal theorem by finite sampling.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json
import re

BASE = Path(__file__).resolve().parents[1]
COUNTS = {}


def check(label, condition):
    if not condition:
        raise AssertionError(label)
    COUNTS[label] = COUNTS.get(label, 0) + 1


def identity(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def mm(A, B):
    return [[sum((a*b for a, b in zip(row, col)), Q(0)) for col in zip(*B)] for row in A]


def mv(A, v):
    return [sum((a*b for a, b in zip(row, v)), Q(0)) for row in A]


def dot(v, w):
    return sum((a*b for a, b in zip(v, w)), Q(0))


def kron(A, B):
    return [[a*b for a in rowa for b in rowb] for rowa in A for rowb in B]


def bit(p):
    return [[1-p, p], [p, 1-p]]


def inv_bit(p):
    d = 1-2*p
    return [[(1-p)/d, -p/d], [-p/d, (1-p)/d]]


def kernel(ps, inverse=False):
    P = [[Q(1)]]
    for p in ps:
        P = kron(P, inv_bit(p) if inverse else bit(p))
    return P


def rank(A):
    if not A:
        return 0
    A = [list(row) for row in A]
    m, n, r = len(A), len(A[0]), 0
    for j in range(n):
        pivot = next((i for i in range(r, m) if A[i][j]), None)
        if pivot is None:
            continue
        A[r], A[pivot] = A[pivot], A[r]
        d = A[r][j]
        A[r] = [x/d for x in A[r]]
        for i in range(m):
            if i != r and A[i][j]:
                c = A[i][j]
                A[i] = [x-c*y for x, y in zip(A[i], A[r])]
        r += 1
        if r == m:
            return r
    return r


def words(max_len, alphabet=(0, 1)):
    for n in range(max_len+1):
        yield from product(alphabet, repeat=n)


def emissions(k):
    return [[1-Q(i+1, k+2), Q(i+1, k+2)] for i in range(k)]


def vector(P, E, w):
    v = [Q(1)]*len(P)
    for a in reversed(w):
        pv = mv(P, v)
        v = [row[a]*x for row, x in zip(E, pv)]
    return v


def probability(P, E, w):
    return sum(vector(P, E, w), Q(0))/len(P)


def path_probability(P, E, w):
    """Direct enumeration over hidden paths, independent of vector recursion."""
    if not w:
        return Q(1)
    out = Q(0)
    for path in product(range(len(P)), repeat=len(w)):
        p = Q(1, len(P))
        for t, (i, a) in enumerate(zip(path, w)):
            p *= E[i][a]
            if t:
                p *= P[path[t-1]][i]
        out += p
    return out


def feature(P, E, w):
    return mv(P, vector(P, E, w))


def assert_model(P, E):
    k = len(P)
    check('stochastic symmetric examples', all(sum(row)==1 and min(row)>=0 for row in P)
          and all(P[i][j]==P[j][i] for i in range(k) for j in range(k)))
    check('stochastic emissions', all(sum(row)==1 and min(row)>=0 for row in E))


def main():
    regular = [[], [Q(0)], [Q(1)], [Q(1, 3)], [Q(1, 5), Q(2, 3)],
               [Q(0), Q(1)], [Q(1, 7), Q(2, 5), Q(4, 5)]]
    singular = [[Q(1, 2)], [Q(0), Q(1, 2)], [Q(1, 2), Q(1, 3), Q(1, 2)]]
    for ps in regular+singular:
        P = kernel(ps)
        E = emissions(len(P))
        assert_model(P, E)
        expected_rank = 2**sum(p != Q(1, 2) for p in ps)
        check('switching matrix rank', rank(P)==expected_rank)
        if ps in regular:
            check('explicit inverse', mm(kernel(ps, True), P)==identity(len(P)))
            frame = []
            for w in words(len(P)-1):
                f = feature(P, E, w)
                if rank(frame+[f]) > len(frame):
                    frame.append(f)
                if len(frame)==len(P):
                    break
            check('word span from distinct dependent emissions', len(frame)==len(P))
        for u in words(2):
            fu = feature(P, E, u)
            for v in words(2):
                fv = feature(P, E, v)
                prefix = tuple(reversed(u))
                G = sum((probability(P, E, prefix+(a,)+v) for a in (0, 1)), Q(0))
                check('observable Gram identity', G==dot(fu, fv)/len(P))
                for a in (0, 1):
                    H = probability(P, E, prefix+(a,)+v)
                    check('observable symbol identity', H==dot([E[i][a]*fu[i] for i in range(len(P))], fv)/len(P))
                J = sum((probability(P, E, prefix+(a, b)+v) for a in (0, 1) for b in (0, 1)), Q(0))
                check('observable transition identity', J==dot(mv(P, fu), fv)/len(P))
        if len(P) <= 2:
            for w in words(5):
                check('hidden-path versus forward probability', probability(P, E, w)==path_probability(P, E, w))

    for fast_count in (2, 3):
        slowP = bit(Q(1, 3))
        fullP = kron(slowP, [[Q(1, fast_count)]*fast_count for _ in range(fast_count)])
        fullE = emissions(2*fast_count)
        averageE = [[sum((fullE[s*fast_count+f][a] for f in range(fast_count)), Q(0))/fast_count
                     for a in (0, 1)] for s in (0, 1)]
        assert_model(fullP, fullE)
        assert_model(slowP, averageE)
        for w in words(7):
            check('fresh-coordinate lumping', probability(fullP, fullE, w)==probability(slowP, averageE, w))

    fairP = bit(Q(1, 2))
    fibre_pairs = [(Q(1, 4), Q(3, 4), Q(1, 3), Q(2, 3)),
                   (Q(0), Q(1), Q(1, 2), Q(1, 2)),
                   (Q(1, 8), Q(3, 8), Q(1, 5), Q(3, 10)),
                   (Q(1, 4), Q(1, 4), Q(1, 4), Q(3, 4))]
    for a,b,c,d in fibre_pairs:
        E = [[1-a,a], [1-b,b]]
        F = [[1-c,c], [1-d,d]]
        same = all(probability(fairP,E,w)==probability(fairP,F,w) for w in words(7))
        check('complete binary fibre criterion', same==(a+b==c+d))
        for w in words(5):
            expected = Q(1)
            for y in w:
                expected *= (a+b)/2 if y else 1-(a+b)/2
            check('fair observations are iid', probability(fairP,E,w)==expected)
    for s in [Q(j,4) for j in range(-2,11)]:
        for a in [Q(j,8) for j in range(-4,13)]:
            check('binary feasible interval', ((0<=a<=1) and (0<=s-a<=1)) == (max(0,s-1)<=a<=min(1,s)))
    check('separated non-permutation example', {Q(1,4),Q(3,4)} != {Q(1,3),Q(2,3)})

    lib = BASE/'lean/IndependentSwitching'
    pal = BASE/'lean/palomar/IndependentSwitching'
    for path in [*lib.glob('*.lean'),pal/'Solution.lean']:
        clean = re.sub(r'/\-.*?\-/', '', path.read_text(), flags=re.S)
        clean = re.sub(r'--[^\n]*', '', clean)
        check('proof-bearing sources have no holes or new axioms', not re.search(r'\b(sorry|admit|axiom)\b', clean))
    def block(path):
        return path.read_text().split('-- BEGIN SHARED DEFINITIONS\n')[1].split('-- END SHARED DEFINITIONS')[0]
    check('independent challenge definitions match', block(lib/'Defs.lean')==block(pal/'Challenge.lean'))
    config=json.loads((pal/'comparator.json').read_text())
    challenge=(pal/'Challenge.lean').read_text()
    solution=(pal/'Solution.lean').read_text()
    check('challenge imports only Mathlib', re.findall(r'^import (.*)$',challenge,re.M)==['Mathlib'])
    for qualified in config['theorem_names']:
        name=qualified.rsplit('.',1)[1]
        def statement(text):
            return re.sub(r'\s+',' ',text.split('theorem '+name,1)[1].split(' := by',1)[0]).strip()
        check('challenge and solution statements match',statement(challenge)==statement(solution))
        check('solution delegates to matching proof', 'exact IndependentSwitching.'+name in solution)
    print(json.dumps({'status':'PASS','arithmetic':'exact rational; Python standard library',
                      'runtime_verification_record':'checks/VERIFICATION.md','checks':COUNTS,
                      'total_checks':sum(COUNTS.values())},indent=2))


if __name__=='__main__':
    main()
