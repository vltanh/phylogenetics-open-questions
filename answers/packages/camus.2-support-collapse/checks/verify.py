"""Check CAMUS quartet examples and robust-cutoff formulas with exact arithmetic."""
from fractions import Fraction as Q
from itertools import product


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
total_harm = tuple(a + b for a, b in zip(high_harm, profile(low_harm, Q(11, 20), (0, 0, 0))))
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
checks = 0
for b in profiles:
    for eta in (Q(0), Q(1, 100), Q(1, 50), Q(1, 20), Q(1, 4), Q(2, 7)):
        f = tuple((1 - eta) * x + eta * y for x, y in zip(p, b))
        if eta < limit:
            assert camus(f, t) == {0, 1}
            checks += 1
        tree = (Q(3, 5), Q(1, 5), Q(1, 5))
        if eta < Q(2, 7):
            f = tuple((1 - eta) * x + eta * y for x, y in zip(tree, b))
            assert camus(f, t) == {0}
            checks += 1

print(f"Checked exact help and harm examples, contamination boundary, and {checks} grid cases.")
