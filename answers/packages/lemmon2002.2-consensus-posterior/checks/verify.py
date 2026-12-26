#!/usr/bin/env python3
"""Independent exact checks of actual JC pruning and the stated metaGA setting.

No floating-point likelihood or Monte Carlo estimate is used.  The literal
algorithm enumerator mutates one non-elite individual, then applies strict
improvement; it is separate from the product-kernel implementation.
"""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from pathlib import Path
import json

COUNTS = defaultdict(int)


def check(value, category):
    assert value, category
    COUNTS[category] += 1


def transition(x, a, b):
    return (1 + 3*x)/4 if a == b else (1-x)/4


def pruning(edges, pattern):
    e0, e1, e2, e3, e4 = edges
    s0, s1, s2, s3 = pattern
    return sum((F(1, 4)*transition(e0, a, b)*transition(e1, a, s0)
                *transition(e2, a, s1)*transition(e3, b, s2)
                *transition(e4, b, s3)
                for a, b in product(range(4), repeat=2)), F(0))


def mono(x):
    return len(set(x)) == 1


def potential(x):
    return 0 if mono(x) else sum(a != 0 for a in x)


def direct_generation(x, mode):
    """Literal 2-individual improve/NNI generation, independent proposals.

    At selection both individuals equal the population's best tree.  The elite
    is not mutated.  The other individual chooses either alternate quartet.
    Probability CP rejects an NNI with the old split's population frequency.
    """
    n = len(x)
    if mono(x):
        return {x: F(1)}
    alternatives = [tuple(b for b in range(3) if b != a) for a in x]
    out = defaultdict(F)
    for proposal in product(*alternatives):
        for accepted in product((False, True), repeat=n):
            probability = F(1, 2**n)
            nxt = []
            for i, (old, proposed, accept) in enumerate(zip(x, proposal, accepted)):
                allow = F(1) if mode == "strict" else F(n-x.count(old), n)
                probability *= allow if accept else 1-allow
                # T0 is the unique better score; the two other scores are tied.
                nxt.append(0 if accept and proposed == 0 else old)
            if probability:
                out[tuple(nxt)] += probability
    return dict(out)


def kernel_generation(x, mode):
    if mono(x):
        return {x: F(1)}
    n = len(x)
    rows = []
    for a in x:
        r = F(1, 2) if mode == "strict" else F(n-x.count(a), 2*n)
        rows.append({0: F(1)} if a == 0 else {0: r, a: 1-r})
    out = {}
    for y in product(*(row.keys() for row in rows)):
        prob = F(1)
        for row, b in zip(rows, y):
            prob *= row[b]
        if prob:
            out[y] = prob
    return out


def jc_checks():
    a, b = (0, 0, 1, 1), (0, 1, 0, 1)
    for d in range(2, 21):
        for k in range(1, d):
            x = F(k, d)
            good, bad = pruning([x]*5, a), pruning([x]*5, b)
            aa = (1-x)*(4*x**4+3*x**3+7*x*x+x+1)/256
            bb = (1-x)**2*(4*x**3+x*x+2*x+1)/256
            check(good == aa and bad == bb, "JC polynomial identities")
            check(good-bad == x*x*(1-x)*(x*x+1)/32 and good > bad > 0,
                  "strict JC score ordering")
    good, bad = pruning([F(1,2)]*5, a), pruning([F(1,2)]*5, b)
    check((good, bad) == (F(31,4096), F(11,4096)), "exact likelihoods")
    check(good/(good+2*bad) == F(31,53), "exact integrated posterior")
    for edges in ([F(1,2)]*5, [F(1,7), F(2,7), F(3,7), F(4,7), F(5,7)]):
        all_probs = [pruning(edges, p) for p in product(range(4), repeat=4)]
        check(all(p >= 0 for p in all_probs) and sum(all_probs) == 1,
              "all 256 site-pattern probabilities")
    # Independent exact cubature of a separately affine five-variable polynomial.
    # On every box, the 32-corner mean equals its normalized Lebesgue integral.
    for lo, hi in [(F(0), F(1)), (F(1,5), F(3,5)), (F(0), F(1,20))]:
        for pattern in (a, b, (0,0,0,0), (0,1,2,3), (0,1,0,2)):
            corners = sum((pruning(edges, pattern)
                           for edges in product((lo, hi), repeat=5)), F(0))/32
            mid = pruning([(lo+hi)/2]*5, pattern)
            check(corners == mid, "five-dimensional exact integration")


def population_checks():
    q = [F(5,9), F(2,9), F(2,9)]
    first = [F(0)]*3
    for a, b in product(range(3), repeat=2):
        winner = 0 if a == 0 or b == 0 else a
        first[winner] += F(1,9)
    check(first == q, "initial two-draw law")
    for n in range(1, 6):
        states = list(product(range(3), repeat=n))
        for mode in ("strict", "probability"):
            kernels = {x: kernel_generation(x, mode) for x in states}
            delta = F(1,2) if mode == "strict" else F(1,2*n)
            for x in states:
                row = kernels[x]
                check(row == direct_generation(x, mode), "literal vs reduced generation")
                check(sum(row.values()) == 1 and all(p >= 0 for p in row.values()),
                      "stochastic kernel rows")
                for a in (1, 2):
                    check(row.get((a,)*n, F(0)) == (1 if x == (a,)*n else 0),
                          "wrong-consensus mass invariance")
                check(sum(p*potential(y) for y,p in row.items()) <= (1-delta)*potential(x),
                      "drift inequality")
            # Solve the absorbing chain exactly in increasing number of wrong labels.
            hit = {}
            for x in sorted(states, key=lambda z: sum(a != 0 for a in z)):
                if mono(x):
                    hit[x] = tuple(F(int(x[0] == a)) for a in range(3))
                else:
                    row = kernels[x]
                    denominator = 1-row.get(x,F(0))
                    check(denominator > 0, "positive progress")
                    hit[x] = tuple(sum((p*hit[y][a] for y,p in row.items() if y != x), F(0))
                                   / denominator for a in range(3))
                    check(hit[x] == (F(1),F(0),F(0)), "exact absorption solution")
            terminal = [F(0)]*3
            for x in states:
                probability = F(1)
                for a in x:
                    probability *= q[a]
                for a in range(3):
                    terminal[a] += probability*hit[x][a]
            check(terminal == [1-q[1]**n-q[2]**n, q[1]**n, q[2]**n],
                  "finite population terminal law")
            if n <= 3:
                mu = {x: __import__('functools').reduce(lambda a,b:a*b,(q[a] for a in x),F(1))
                      for x in states}
                for t in range(13):
                    unsettled = sum(p for x,p in mu.items() if not mono(x))
                    check(unsettled <= n*(1-delta)**t, "finite-horizon tail")
                    nxt = defaultdict(F)
                    for x, px in mu.items():
                        for y, pxy in kernels[x].items():
                            nxt[y] += px*pxy
                    mu = dict(nxt)
    posterior = [F(31,53),F(11,53),F(11,53)]
    previous = F(0)
    for n in range(2, 51):
        terminal = [1-2*F(2,9)**n,F(2,9)**n,F(2,9)**n]
        tv = sum(abs(a-b) for a,b in zip(terminal,posterior))/2
        check(tv == F(22,53)-2*F(2,9)**n, "exact finite TV error")
        check(tv > previous, "error increases with population count")
        previous = tv


def main():
    jc_checks()
    population_checks()
    report = {"status":"passed", "arithmetic":"exact rational",
              "checks":dict(COUNTS), "assertions":sum(COUNTS.values()),
              "lean_compiled":False, "metapiga_executable_run":False}
    print(json.dumps(report,indent=2))
    (Path(__file__).parent / "verification.json").write_text(json.dumps(report,indent=2)+"\n")


if __name__ == "__main__":
    main()
