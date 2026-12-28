"""Verify the two algorithms and first-exit bound against independent lookbacks."""
from fractions import Fraction as Q
from random import Random

from mpmath import mp

from smuve import CausalLine, ORIGIN, ZERO, add, scale, stream, zeta_components


def direct(m, n, match, gap, marked, corridor=None, whole_gap=True):
    def inside(i, j):
        return corridor is None or corridor[i][0] <= j <= corridor[i][1]

    table = {(0, 0): ORIGIN}
    for i in range(m + 1):
        for j in range(n + 1):
            if (i, j) == (0, 0) or not inside(i, j):
                continue
            value = ZERO
            if i and j:
                diag = scale(table.get((i - 1, j - 1), ZERO), match(i, j))
                value = add(diag, (0, diag[0], 0, 0))
            for dx, dy, count in ((0, 1, j), (1, 0, i)):
                for k in range(1, count + 1):
                    if whole_gap and not inside(i - dx * k, j - dy * k):
                        break
                    prior = table.get((i - dx * k, j - dy * k), ZERO)
                    edge = scale(prior, gap(k))
                    value = add(value, edge, (0, 0, edge[0], prior[0] * marked(k)))
            table[i, j] = value
    return table[m, n]


def causal(m, n, match, gap, marked):
    def lines(size):
        lag = [0] + [gap(k) for k in range(1, size)]
        mark = [0] + [marked(k) for k in range(1, size)]
        return [CausalLine(size, lag) for _ in ZERO] + [CausalLine(size, mark)]

    columns = [lines(m + 1) for _ in range(n + 1)]
    previous = None
    for i in range(m + 1):
        current, rows = [], lines(n + 1)
        for j in range(n + 1):
            row, col = [x.value for x in rows], [x.value for x in columns[j]]
            sums = add(row, col)
            diag = scale(previous[j - 1], match(i, j)) if i and j else ZERO
            init = ORIGIN if (i, j) == (0, 0) else ZERO
            value = add(init, diag, sums[:4], (0, diag[0], sums[0], sums[4]))
            current.append(value)
            for stream_pair, coordinate in zip(zip(rows, columns[j]), (*value, value[0])):
                for line in stream_pair:
                    line.append(coordinate)
        previous = current
    return previous[n]


def check_exact():
    rng = Random(200906)
    components = [(Q(1, 5), Q(2, 5)), (Q(1, 8), Q(3, 4))]
    signed = [(Q(1, 8), Q(3, 4)), (-Q(1, 8), Q(1, 5))]
    probability = Q(1, 6)

    def gap(k):
        return probability * sum(d * q ** (k - 1) for d, q in components)

    def mark(k):
        return probability * sum(d * q ** (k - 1) for d, q in signed)

    tested = 0
    for m in range(7):
        for n in range(7):
            weight = [[Q(rng.randrange(0, 9), 8) for _ in range(n)] for _ in range(m)]

            def match(i, j):
                return weight[i - 1][j - 1]

            exact = direct(m, n, match, gap, mark)
            assert exact == causal(m, n, match, gap, mark)
            zeta = lambda k: Q(3, 40 * k * k)
            zeta_mark = lambda k: Q(k - 1, 80 * k * k)
            assert direct(m, n, match, zeta, zeta_mark) == causal(m, n, match, zeta, zeta_mark)
            full = [(0, n)] * (m + 1)
            assert stream(m, n, match, probability, components, signed, full, 2) == (exact, 0)
            for _ in range(4):
                corridor = [tuple(sorted((rng.randrange(n + 1), rng.randrange(n + 1))))
                            for _ in range(m + 1)]
                if m:
                    corridor[0] = (0, corridor[0][1])
                    corridor[-1] = (corridor[-1][0], n)
                else:
                    corridor[0] = (0, n)
                restricted, leakage = stream(
                    m, n, match, probability, components, signed, corridor, 2
                )
                assert restricted == direct(m, n, match, gap, mark, corridor)
                assert 0 <= exact[0] - restricted[0] <= leakage
                _, discounted = stream(
                    m, n, match, probability, components, signed, corridor, 2, Q(1, 2)
                )
                assert exact[0] - restricted[0] <= discounted <= leakage
                tested += 1
    corridor = [(0, 1), (0, 0), (0, 1)]
    assert direct(2, 1, lambda i, j: Q(1, 2), gap, mark, corridor)[0] < direct(
        2, 1, lambda i, j: Q(1, 2), gap, mark, corridor, whole_gap=False
    )[0]
    restarted = [(0, 2), (0, -1), (0, 2)]
    v, leakage = stream(2, 2, lambda i, j: Q(1, 2), probability,
                        components, signed, restarted, 2)
    assert v == ZERO
    assert direct(2, 2, lambda i, j: Q(1, 2), gap, mark)[0] <= leakage
    print(f"98 exact convolution tables and {tested} exact corridor certificates")
    print("Checked gaps that exit and reenter, and tested a disconnected corridor")


def check_quadrature():
    mp.dps = 38
    eps, delta = mp.mpf("0.0005"), mp.mpf("0.002")
    a = (1 - eps) / (1 + eps)
    count, ranks = 0, []
    for shape in ("1.2", "1.65", "2.75"):
        s = mp.mpf(shape)
        limit = 129
        positive, marked = zeta_components(s, limit, eps, delta)
        ranks.append((len(positive), len(marked)))
        assert mp.fsum(d / (1 - q) for d, q in positive) <= 1
        for k in range(1, limit + 1):
            g = k ** (-s) / mp.zeta(s)
            approx = mp.fsum(d * q ** (k - 1) for d, q in positive)
            mark = mp.fsum(d * q ** (k - 1) for d, q in marked)
            assert a * g <= approx <= g
            assert abs(mark - g * mp.log(k)) <= delta * g
            count += 1
    print(f"{count} high-precision positive and signed kernel spot checks; ranks {ranks}")


if __name__ == "__main__":
    check_exact()
    check_quadrature()
