"""Independent finite checks, including exact integer certificates."""
from fractions import Fraction
from functools import cache
from itertools import permutations, product
import json

import algorithms as alg


def agreement(x, y):
    return sum(a == b for a, b in zip(x, y))


def encode(t):
    if t[0] == 'L':
        return [('L', t[1])]
    return [('J', t[1])] + encode(t[2]) + encode(t[3])


def decode(tokens):
    stack = []
    for kind, label in reversed(tokens):
        if kind == 'L':
            stack.append(('L', label))
        else:
            left, right = stack.pop(), stack.pop()
            stack.append(('J', label, left, right))
    assert len(stack) == 1
    return stack[0]


@cache
def expressions(alphabet, leaves):
    if leaves == 1:
        return tuple(('L', a) for a in range(alphabet))
    return tuple(('J', s, l, r)
                 for k in range(1, leaves)
                 for s in (False, True)
                 for l in expressions(alphabet, k)
                 for r in expressions(alphabet, leaves - k))


def exact_certificate(n, numerator, denominator, k):
    """M(a+2)^N < 3^N a^k after clearing rational denominators."""
    N = n * (n - 1) // 2
    assert numerator > denominator > 0 and 0 <= k <= N
    M = (n + 2) ** (2 * n - 1)
    left = M * (numerator + 2 * denominator) ** N
    right = 3 ** N * numerator ** k * denominator ** (N - k)
    assert left < right
    bit_gap = right.bit_length() - left.bit_length()
    # Since left < 2^L and right >= 2^(R-1), failure < 2^(1-bit_gap).
    return dict(taxa=n, pairs=N, a=f'{numerator}/{denominator}',
                forbidden_agreement=k, maximum_agreement=k - 1,
                ratio_upper_bound=str(Fraction(k - 1, N)),
                failure_probability_strictly_below_power_of_two=1 - bit_gap,
                integer_inequality_verified=True)


def verify_counting():
    moments = 0
    for N in range(8):
        y = tuple(i % 3 for i in range(N))
        for a in (Fraction(3, 2), Fraction(2), Fraction(5, 3)):
            total = sum((a ** agreement(x, y) for x in product(range(3), repeat=N)), Fraction())
            assert total == (a + 2) ** N
            moments += 1
    prefix_checks = 0
    for n in range(1, 5):
        seen = set()
        for t in expressions(n, n):
            tokens = encode(t)
            assert len(tokens) == 2 * n - 1
            assert decode(tokens) == t
            assert tuple(tokens) not in seen
            seen.add(tuple(tokens))
            prefix_checks += 1
        assert len(seen) <= (n + 2) ** (2 * n - 1)
    # Exhaustively verify the bad-word inequality for several finite families.
    families_checked = 0
    for N in range(1, 7):
        candidates = [tuple((i + shift) % 3 for i in range(N)) for shift in range(3)]
        candidates += [tuple(0 for _ in range(N))]
        words = list(product(range(3), repeat=N))
        for a in (Fraction(3, 2), Fraction(2)):
            for k in range(N + 2):
                bad = sum(any(agreement(x, y) >= k for y in candidates) for x in words)
                assert bad * a ** k <= len(candidates) * (a + 2) ** N
                families_checked += 1
    certs = []
    for n, q, a in ((500, Fraction(49,100), Fraction(98,51)),
                    (1000, Fraction(9,20), Fraction(18,11)),
                    (2000, Fraction(21,50), Fraction(42,29))):
        N = n * (n - 1) // 2
        k = (q.numerator * N + q.denominator - 1) // q.denominator
        certs.append(exact_certificate(n, a.numerator, a.denominator, k))
    return dict(moment_identities=moments, prefix_round_trips=prefix_checks,
                bad_word_bounds=families_checked, finite_certificates=certs)


def assert_ratio(got, target, n):
    """Compare (24 sqrt n + 1) got and (8 sqrt n + 1) target exactly."""
    excess = 24 * got - 8 * target
    assert got >= target or (excess >= 0 and excess**2 * n >= (target - got)**2)


def verify_rotation(n):
    comparisons = 0
    for mask in product((0, 2, 4, 6), repeat=n*(n-1)//2):
        d = alg.digraph(n, mask)
        prefix, orders = alg.order_trials(d)
        for length in range(n+1):
            partial = prefix[:length]
            leaves = product((0, 1), repeat=n-length)
            expected = sum(alg.benefit(d, partial + suffix) for suffix in leaves) << length
            assert alg.conditional(d, partial) == expected
            if length:
                assert expected >= alg.conditional(d, partial[:-1])
        forwards = []
        for order in orders:
            rank = alg.ranked(order)
            forwards.append(sum(d[x][y] for x in range(n) for y in range(n)
                                if rank[x] < rank[y]))
        weight = sum(sum(row) for row in d)
        singles = sum((d[x][y] - d[y][x])**2 for x, y in product(range(n), repeat=2))
        assert sum(forwards) + sum(forwards[:2]) == 4 * weight + 2 * alg.benefit(d, prefix)
        assert max(forwards) * 2 >= weight
        assert n * (32 * max(forwards) - 16 * weight)**2 >= singles**2
        comparisons += 1
    return comparisons


def verify_sparse(n, alphabet):
    tables = alg.plans(n)
    words = tuple(alg.profile(t) for t in tables)
    minimum = None
    checked = 0
    for masks in product(alphabet, repeat=n*(n-1)//2):
        table = alg.sparse(n, masks)
        assert table in tables
        got = alg.value(masks, alg.profile(table))
        best = max(alg.value(masks, w) for w in words)
        size = sum(mask.bit_count() for mask in masks)
        assert 3 * got >= size
        assert_ratio(got, best, n)
        if all(mask & 6 != 6 for mask in masks):
            assert_ratio(got, size, n)
        if all(mask in (1, 2, 4) for mask in masks):
            minimum = min(best, minimum if minimum is not None else best)
        checked += 1
    return dict(exhaustive_inputs=checked, least_complete_optimum=minimum)


def verify_grids():
    n = 4
    checked = 0
    for t, (f, g) in alg.plans(n).items():
        rf, rg = alg.ranked(f), alg.ranked(g)
        for k in range(1, n + 2):
            b = n // k + 1
            cells = tuple((rf[x] // b, rg[x] // b) for x in range(n))
            assert all(max(c) < k for c in cells)
            choices = {}
            for x, c in enumerate(cells):
                choices.setdefault(c, []).append(x)
            for reps in product(*choices.values()):
                assignment = dict(zip(choices, reps, strict=True))
                v = alg.pull(t, [assignment[c] for c in cells])
                assert v in alg.plans(n)
                mismatches = 0
                for x, y in product(range(n), repeat=2):
                    if cells[x][0] != cells[y][0] and cells[x][1] != cells[y][1]:
                        assert alg.compare(cells[x], cells[y]) == v[x][y] == t[x][y]
                    mismatches += t[x][y] != v[x][y]
                assert k * mismatches <= 2 * n**2
                checked += 1
    return checked


def verify_affine():
    count = 0
    for p in (2, 3, 5, 7):
        seeds = tuple(product(range(p), repeat=2))
        for i, j in alg.pairs(p):
            image = {((a*i+b) % p, (a*j+b) % p) for a, b in seeds}
            assert image == set(seeds)
        functions = [tuple((x*x + 2*y + x*y) % 3 for x in range(p)) for y in range(p)]
        for s in range(1, p+1):
            for fun in functions:
                errors = [p * sum(fun[(a*i+b) % p] for i in range(s)) - s * sum(fun)
                          for a, b in seeds]
                assert sum(errors) == 0
                assert sum(e*e for e in errors) <= 4 * p**4 * s
                count += 1
    return count


def verify_trials():
    n = 3
    masks = (6, 1, 4)
    w = alg.reward(n, masks)
    for t in alg.plans(2):
        for a in product(range(2), repeat=n):
            for b in product(range(2), repeat=n):
                def local(x, c):
                    return sum(alg.bilateral(w, t, x, y, c, a[y] if y < x else b[y])
                               for y in range(n) if x != y)

                diff = sum(local(x, b[x]) - local(x, a[x]) for x in range(n))
                score_b = alg.value(masks, alg.profile(alg.pull(t, b)))
                score_a = alg.value(masks, alg.profile(alg.pull(t, a)))
                assert score_b - score_a == diff
    tested = 0
    best = -1
    for trial in alg.board_trials(n, masks, k=2, s=2):
        assert trial in alg.plans(n)
        best = max(best, alg.value(masks, alg.profile(trial)))
        tested += 1
    assert tested == len(alg.plans(4)) * n**2 * 4**2
    assert best == alg.optimum(n, masks)
    small = alg.dense(n, masks, k=2)
    assert alg.value(masks, alg.profile(small)) == best
    assert alg.dense(4, (1, 2, 4, 3, 5, 6), k=1) in alg.plans(4)
    return dict(affine_trials=tested, best_sampled=best)


def verify_rectangles():
    """Optimize over all right sets by signs for every possible left set."""
    tested = 0
    worst = {}
    for p in (2, 3):
        cloud = list(product(range(p), repeat=2))
        size = p**2
        maximum = 0
        for palette in product((0, 1), repeat=p):
            scaled = [[p * alg.label_at(p, palette, u, v) - sum(palette)
                       for v in cloud] for u in cloud]
            for flags in product((0, 1), repeat=size):
                col = [sum(s * row[j] for s, row in zip(flags, scaled, strict=True))
                       for j in range(size)]
                bound = max(sum(max(v, 0) for v in col), -sum(min(v, 0) for v in col))
                assert p * bound**2 <= (2 * p * size**2)**2
                maximum = max(maximum, bound)
                tested += 1
        worst[str(p)] = str(Fraction(maximum, p*size**2))
    for p in (5, 7, 13, 17):
        cloud = tuple(product(range(p), repeat=2))
        size = p**2
        for color in range(3):
            palette = alg.residue_map(p, (Fraction(2, 7), Fraction(3, 7), Fraction(1, 7)))
            count = palette.count(color)
            for predicate in (lambda v: v[0] < p//2, lambda v: v[0] <= v[1],
                              lambda v: (v[0]**2 + v[1]**2) % p < p//2):
                right = [v for v in cloud if predicate(v)]
                totals = [sum(p * (alg.label_at(p, palette, u, v) == color) - count
                              for v in right) for u in cloud]
                assert sum(totals) == 0
                bound = sum(max(0, t) for t in totals)
                assert p * bound**2 <= (2 * p * size**2)**2
    return dict(palette_and_left_sets=tested, normalized_maximum=worst)


def query(table, x, y, z):
    return Fraction((table[x][y] == 0) + (table[x][z] == 1) + (table[y][z] == 1), 3)


def verify_payoff():
    triples = [(x, y, z) for x in range(3) for y in range(3, 6) for z in range(6, 9)]
    triples += [(i, i+1, i+2) for i in (0, 3, 6)]
    f = tuple(range(9))
    g = tuple(base + k for base in (3, 0, 6) for k in (1, 0, 2))
    table = alg.from_orders(f, g)
    assert all(query(table, *t) == 1 for t in triples)
    assert query(table, 0, 2, 1) < 1
    board = tuple(product(range(2), repeat=2))
    flat = [[alg.compare(x, y) for y in board] for x in board]
    for weights in product(range(3), repeat=len(board)):
        if not any(weights):
            continue
        total = sum(weights[x] * weights[y] * weights[z] * query(flat, x, y, z)
                    for x, y, z in product(range(len(board)), repeat=3))
        assert total == Fraction(sum(weights)**3, 3)
    m = 5
    tests = ((0, 2, 1), (1, 3, 4), (0, 1, 3))
    checked = 0
    for k in range(1, m+1):
        width = m // k + 1
        bounds = []
        for order in permutations(range(m)):
            block = [order[i] // width for i in range(m)]
            collisions = sum(block[x] == block[y] for t in tests
                             for x, y in ((t[0], t[1]), (t[0], t[2]), (t[1], t[2])))
            ties = Fraction(collisions, 3 * len(tests))
            bounds.append(int(order[0] == 0) + ties/2)
            checked += 1
        assert sum(bounds) * k <= 2 * len(bounds)
    return dict(ordered_cousins=len(triples), envelope_permutations=checked)


def verify_compilation():
    n = 4
    tests = ((0, 1, 2), (3, 2, 0), (2, 0, 1), (1, 0, 3))
    weights = {pair: [Fraction(0)] * 3 for pair in alg.pairs(n)}
    for x, y, z in tests:
        for i, j, c in ((x, y, 0), (x, z, 1), (y, z, 1)):
            if i > j:
                i, j, c = j, i, 2 if c else 0
            weights[i, j][c] += Fraction(1, len(tests)*3)
    assert sum(sum(row) for row in weights.values()) == 1
    for table in alg.plans(n):
        actual = sum(weights[x, y][table[x][y]] for x, y in alg.pairs(n))
        assert actual == sum(query(table, *t) for t in tests) / len(tests)
    p = 13
    used = set()
    for x, y, c in alg.lift_requests(n, p, weights):
        assert x < y and (x, y) not in used
        used.add((x, y))
        assert weights[x[0], y[0]][c] > 0
    for row in weights.values():
        palette = alg.residue_map(p, row)
        for c in range(3):
            assert 0 <= row[c] - Fraction(palette.count(c), p) < Fraction(1, p)
    for t in alg.plans(4):
        # Two original taxa, each with two copies.
        scores = (Fraction(1, 7), Fraction(1, 3), Fraction(3, 8))
        fractional = sum(scores[t[i][j]] for i in range(2) for j in range(2, 4))
        samples = [alg.pull(t, (i, j)) for i in range(2) for j in range(2, 4)]
        assert all(s in alg.plans(2) for s in samples)
        assert fractional == sum(scores[s[0][1]] for s in samples)
        assert fractional <= 4 * max(scores[s[0][1]] for s in samples)
    for t in alg.plans(2):
        lift = alg.pull(t, (0, 0, 1, 1))
        assert lift in alg.plans(4)
        assert all(lift[i][j] == t[0][1] for i in range(2) for j in range(2, 4))
    return dict(thin_requests=len(used), field_size=p)


def verify():
    if not __debug__:
        raise RuntimeError("assertions are required")
    return dict(
        counting=verify_counting(),
        exhaustive_digraphs=verify_rotation(4),
        general_sets=verify_sparse(3, range(8)),
        thin_sets=verify_sparse(4, (0, 1, 2, 4)),
        grid_representatives=verify_grids(),
        affine_error_tests=verify_affine(),
        search=verify_trials(),
        ternary=verify_payoff(),
        rectangles=verify_rectangles(),
        compilation=verify_compilation(),
        status="passed",
    )


if __name__ == '__main__':
    print(json.dumps(verify(), indent=2))
