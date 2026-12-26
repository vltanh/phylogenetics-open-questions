"""Check labelled heads, Lagrange coefficients and the rank-three constants."""
from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import permutations, product
from math import comb, factorial
from pathlib import Path
import re
import sys

PACKAGE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PACKAGE / "algorithm"))
from count import count, generators, heads, reduced, signatures


def allocations(total, bins):
    if bins == 0:
        if total == 0:
            yield ()
    else:
        for first in range(total + 1):
            for tail in allocations(total - first, bins - 1):
                yield (first, *tail)


def canonical_labelled(arcs):
    """Canonicalize the expanded graph under permutations of internal vertices."""
    indegree = Counter(v for _, v in arcs)
    outdegree = Counter(u for u, _ in arcs)
    internal = {v for e in arcs for v in e if v >= 0}
    groups = defaultdict(list)
    for v in sorted(internal):
        groups[indegree[v], outdegree[v]].append(v)
    parts = [groups[degree] for degree in sorted(groups)]
    vertices = tuple(v for part in parts for v in part)
    return min(
        tuple(sorted((rename.get(u, u), rename.get(v, v)) for u, v in arcs))
        for order in product(*(permutations(part) for part in parts))
        for rename in (dict(zip(vertices, (v for part in order for v in part), strict=True)),)
    )


def labelled_heads(rank, labels):
    """Construct head graphs from individual allocations, then quotient the graphs."""
    found = set()
    for G in generators(rank):
        m, s = len(G.arcs), len(G.sinks)
        if s > labels:
            continue
        for lengths in allocations(labels - s, m):
            if any(not any(lengths[i] for i in pair) for pair in G.parallel):
                continue
            for order in permutations(range(-labels, 0)):
                arcs = [(v, leaf) for v, leaf in zip(G.sinks, order[:s], strict=True)]
                cursor, next_vertex = s, len(G.types)
                for length, (u, v) in zip(lengths, G.arcs, strict=True):
                    for leaf in order[cursor:cursor + length]:
                        arcs.extend(((u, next_vertex), (next_vertex, leaf)))
                        u = next_vertex
                        next_vertex += 1
                    arcs.append((u, v))
                    cursor += length
                assert len(set(arcs)) == len(arcs)
                found.add(canonical_labelled(arcs))
    return len(found)


def stufler_identity(n, rank):
    """Evaluate the printed labelled-generator count for a strict rank."""
    result = Fraction(0)
    for G in generators(rank):
        sink_count = len(G.sinks)
        p = len(G.parallel)
        a = len(G.arcs) - 2 * p
        degree = n - sink_count
        if degree < 0:
            continue
        # Labeling all sinks, ordinary arcs and parallel pairs leaves only
        # the independent exchanges of copies of parallel arcs.
        contribution = Fraction(0)
        for i in range(p + 1):
            exponent = a + 2 * i
            term = comb(degree + exponent - 1, degree) if exponent else int(degree == 0)
            contribution += (-1)**(p - i) * comb(p, i) * term
        result += contribution / len(G.actions)
    return result


def lagrange_row(n, k, max_rank):
    """Use the differential recurrence for coefficients of (1-B(z)/z)^(-n)."""
    head_data = heads(n, k)
    head_data[2, 0] = Fraction(1, 2)
    divided = {(i - 1, h): a for (i, h), a in head_data.items()}
    table = {(0, 0): Fraction(1)}
    for d in range(1, n):
        for r in range(max_rank + 1):
            contributions = (a * (d - j + n*j) * table.get((d-j, r-h), 0)
                             for (j, h), a in divided.items() if j <= d and h <= r)
            table[d, r] = sum(contributions, Fraction(0)) / d
    return [table.get((n-1, r), 0) * factorial(n-1) for r in range(max_rank + 1)]


def asymptotic():
    def derivatives(t, terms):
        values = [Decimal(0)] * 3
        for power, pole, weight in terms:
            a = Decimal(weight.numerator) / Decimal(weight.denominator)
            u = 1 - t
            values[0] += a * t**power / u**pole
            values[1] += a * (power * t**(power-1) / u**pole + pole * t**power / u**(pole+1))
            values[2] += a * (power*(power-1)*t**(power-2) / u**pole
                              + 2*power*pole*t**(power-1) / u**(pole+1)
                              + pole*(pole+1)*t**power / u**(pole+2))
        return values

    with localcontext() as ctx:
        ctx.prec = 50
        terms = [(2, 0, Fraction(1, 2))]
        for (_, sinks, pairs, arcs), w in signatures(3, True).items():
            for q in range(pairs + 1):
                terms.append((sinks, arcs + 2*q, w * comb(pairs, q) * (-1)**(pairs-q)))
            if sinks == 1 and not pairs:
                terms.append((1, 0, -w))
        lo, hi = Decimal("0.0001"), Decimal("0.02")
        assert derivatives(lo, terms)[1] < 1 < derivatives(hi, terms)[1]
        for _ in range(125):
            mid = (lo + hi) / 2
            if derivatives(mid, terms)[1] <= 1:
                lo = mid
            else:
                hi = mid
        tau = (lo + hi) / 2
        B, _, B2 = derivatives(tau, terms)
        radius = tau - B
        pi = Decimal("3.1415926535897932384626433832795028841971693993751")
        amplitude = (radius / (2*pi*B2)).sqrt()
        assert abs(1/radius - Decimal("431.23512629")) < Decimal("5e-8")
        assert abs(amplitude - Decimal("0.00127490270")) < Decimal("5e-12")
        print(f"Rank-three growth and amplitude: {1/radius:.11f}, {amplitude:.13f}.")


def lean_signature_bridge():
    source = (PACKAGE / "lean/GeneratorEnumeration/Defs.lean").read_text()
    declaration = source.split("def rankThreeSignatures", 1)[1].split("/--", 1)[0]
    recorded = {tuple(map(int, row[:3])): int(row[3]) for row in
                re.findall(r"\((\d+),(\d+),(\d+),(\d+)\)", declaration)}
    expected = {(s, p, a): int(8*w) for (h,s,p,a), w in signatures(3, True).items() if h == 3}
    assert recorded == expected


def check():
    exact = heads(3, 3)
    for rank, total in ((1, 2), (2, 15), (3, 192)):
        assert labelled_heads(rank, 2) == total == 2*exact[2, rank]
    assert labelled_heads(1, 3) == factorial(3)*exact[3, 1]
    assert stufler_identity(1, 2) == 1 and (1, 2) not in exact
    assert stufler_identity(2, 2) == Fraction(29, 4)
    assert exact[2, 2] == Fraction(15, 2)
    for n in range(1, 8):
        cap = 3*(n-1)
        computed = reduced(n, 3, cap)
        assert lagrange_row(n, 3, cap) == [count(computed, n, r) for r in range(cap+1)]
    lean_signature_bridge()
    asymptotic()
    print("Independent labelled head graphs, printed-equation comparison, and marked Lagrange coefficients agree.")


if __name__ == "__main__":
    check()
