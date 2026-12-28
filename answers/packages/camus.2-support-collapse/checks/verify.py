"""Check CAMUS quartet examples and robust-cutoff formulas with exact arithmetic."""
from fractions import Fraction as Q
from itertools import product
from math import comb, lcm
from pathlib import Path
import argparse
import csv
import subprocess
from tempfile import TemporaryDirectory


if not __debug__:
    raise RuntimeError("Run the checker with assertions enabled")


def camus(freq, threshold):
    a, b, c = sorted(range(3), key=lambda t: (-freq[t], t))
    if freq[b] - freq[c] > threshold * (freq[b] + freq[c]):
        return {a, b}
    return {a}


def profile(m, conform, off):
    out = [Q(0)] * 3
    for i, x in enumerate(m):
        out[i] += conform * x
        out[off[i]] += (1 - conform) * x
    return tuple(out)


t = Q(1, 2)
p = (Q(3, 5), Q(8, 25), Q(2, 25))
parents = [(Q(13, 20), Q(1, 5)), (Q(7, 20), Q(11, 35))]
displayed = tuple(
    sum(w * ((1 - exponential) * int(q == i) + exponential / 3)
        for i, (w, exponential) in enumerate(parents))
    for q in range(3)
)
assert displayed == p
high_help = tuple(x / 2 for x in p)
high_harm = (Q(3, 5), Q(1, 25), Q(1, 25))
total_help = tuple(a + b for a, b in zip(high_help, profile(high_help, Q(11, 20), (2, 2, 0))))
low_harm = tuple(a - b for a, b in zip(p, high_harm))
total_harm = tuple(a + b for a, b in zip(high_harm, profile(low_harm, Q(11, 20), (1, 0, 0))))
assert total_help == (Q(483, 1000), Q(248, 1000), Q(269, 1000))
assert total_harm == (Q(744, 1000), Q(194, 1000), Q(62, 1000))
assert camus(total_help, t) == {0} and camus(high_help, t) == {0, 1}
assert camus(total_harm, t) == {0, 1} and camus(high_harm, t) == {0}

L = (1 - t) * p[1] - (1 + t) * p[2]
limit = L / (L + 1 + t)
assert limit == Q(2, 77)
for eta in (limit / 2, limit, limit + Q(1, 100)):
    against = ((1 - eta) * p[0], (1 - eta) * p[1], (1 - eta) * p[2] + eta)
    assert (camus(against, t) == {0, 1}) == (eta < limit)

profiles = [(Q(a, 20), Q(b, 20), Q(20 - a - b, 20))
            for a, b in product(range(21), repeat=2) if a + b <= 20]
for b in profiles:
    for eta in (Q(0), Q(1, 100), Q(1, 50), Q(1, 20), Q(1, 4), Q(2, 7)):
        f = tuple((1 - eta) * x + eta * y for x, y in zip(p, b))
        if eta < limit:
            assert camus(f, t) == {0, 1}
        tree = (Q(3, 5), Q(1, 5), Q(1, 5))
        if eta < Q(2, 7):
            f = tuple((1 - eta) * x + eta * y for x, y in zip(tree, b))
            assert camus(f, t) == {0}


def match(x):
    high = tuple((1-x)*Q(17, 25)*a + x*b for a, b in zip(p, high_harm))
    low = tuple(a-b for a, b in zip(p, high))
    err = tuple(a*Q(9, 20) for a in low)
    est = tuple(a+b for a, b in zip(high, profile(low, Q(11, 20), (2, 0, 0))))
    assert sum(high) == Q(17, 25) and 1-sum(err) == Q(107, 125)
    assert camus(est, t) == ({0, 1} if x > Q(596, 621) else {0})
    assert camus(high, t) == ({0, 1} if x < Q(17, 42) else {0})
    scale = lcm(*(a.denominator for a in high+low+err))
    return est, high, scale


def exact(v, k):
    """Integer weight of strict pair success, with the unresolved class integrated out."""
    d = lcm(*(u.denominator for u in v))
    a, b, c = (int(d*u) for u in v)
    unresolved = d-a-b-c
    assert min(a,b,c,unresolved) >= 0
    total = 0
    for z in range(k+1):
        m = 3*z+1
        n = k-z
        if n < 2*m:
            break
        # For fixed z and label-1 count i, sum the binomial tail for label 2.
        # T(r+1,m)=(b+u)T(r,m)+C(r,m-1)b^m u^(r-m+1).
        tail = b**m
        subtotal = 0
        for r in range(m, n-m+1):
            subtotal += comb(n, r) * a**(n-r) * tail
            tail = (b+unresolved)*tail + comb(r, m-1)*b**m*unresolved**(r-m+1)
        total += comb(k,z)*c**z*subtotal
    return Q(total, d**k)


def direct(v, k):
    q = v+(1-sum(v),)
    total = Q(0)
    for sample in product(range(4), repeat=k):
        if camus(tuple(sample.count(i) for i in range(3)), t) == {0,1}:
            term = Q(1)
            for i in sample:
                term *= q[i]
            total += term
    return total


def run(binary, x):
    est, high, k = match(x)
    if x == 0 or x == 1:
        k = 12500
    genes = ('((A,B){},C,D);\n', '((A,C){},B,D);\n', '((A,D){},B,C);\n')
    with TemporaryDirectory(dir=Path.cwd()) as td:
        wd = Path(td)
        (wd/'tree').write_text('(((A,B),C),D);\n')
        with (wd/'genes').open('x') as out:
            for amount, support in [(high, '1'), (tuple(a-b for a,b in zip(est,high)), '0.55')]:
                for count, tree in zip(amount, genes):
                    assert count*k == int(count*k)
                    out.write(tree.format(support)*int(count*k))
        for cutoff, law in [('0', est), ('0.75', high)]:
            cmd = [binary,'-o',cutoff,'-n','1','-q','2','-t','0.5','-s',cutoff,'tree','genes']
            obj = subprocess.run(cmd, cwd=wd, capture_output=True, text=True, check=True)
            rows = list(csv.reader(obj.stdout.splitlines()))[1:]
            assert rows[0] == ['0', '0', '(((A,B),C),D);']
            gain = int(k*law[1]) if camus(law, t) == {0,1} else 0
            assert [r[0] for r in rows] == (['0','1'] if gain else ['0'])
            if gain:
                assert rows[1][1] == '100'
                assert f'dp scored {gain} at root with 1 edges' in obj.stderr
            print(x, k, cutoff, gain, rows[-1][-1])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--camus', type=Path)
    opts = parser.parse_args()
    table = {
        0: (5845, 73015, 25, 92021),
        Q(17,42): (15440, 49152, 1228, 49612),
        Q(1,2): (19173, 42258, 2738, 34538),
        Q(596,621): (49266, 9771, 49667, 217),
        1: (52917, 7662, 57810, 81),
    }
    for x, row in table.items():
        est, high, _ = match(x)
        for v in (est, high):
            assert exact(v,5) == direct(v,5)
        values = tuple(round(100000*exact(v,k)) for k in (100,500) for v in (est,high))
        assert row == values
        print(f'x={x}', *(f'{a/100000:.5f}' for a in values))
        if opts.camus:
            run(opts.camus.resolve(strict=True), x)
