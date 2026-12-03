"""Small exact checks for the critical-FID branch and tree certificates."""

from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from functools import cache
from itertools import product

M, I, X = range(3)
STATIONARY = (Q(2, 3), Q(1, 3))
DIGITS = range(len(STATIONARY))
STEPS = ((1, 1), (0, 1), (1, 0))


def table(time, survival, extension):
    """Metzler (2003), Table 1 with branch exposure time*rate."""
    q = 1 - extension
    z = 1 + time
    return ((1 - q * (z - survival) / z, q * time / z, q * (1 - survival) / z),
            (q * survival / z, 1 - q / z, q * (1 - survival) / z),
            (q * time * survival / ((1 - survival) * z),
             q * (1 - survival * z) / ((1 - survival) * z), 1 - q / z))


def transfer(p, substitution, z):
    mismatch = max(1 - substitution[x][x] for x in DIGITS)
    geometric = z / (1 - z * p[I][I])
    b = tuple(tuple((p[s][t] + p[s][I] * geometric * p[I][t])
                    * (1 + mismatch * (z - 1) if t == M else z)
                    for t in (M, X)) for s in (M, X))
    marker = tuple(p[s][M] + p[s][I] * geometric * p[I][M] for s in (M, X))
    return b, marker


def row_step(row, matrix):
    return tuple(sum(x * t for x, t in zip(row, column)) for column in zip(*matrix))


def row_mass(survival, rho, n):
    return survival + (1 - survival) * rho**(n + 1)


def stationary_weight(word):
    value = Q(1)
    for a in word:
        value *= STATIONARY[a]
    return value


def pair_word(p, substitution, parent, child, z=Q(1)):
    scores = [[[Q(0), Q(0), Q(0)] for _ in range(len(child) + 1)]
              for _ in range(len(parent) + 1)]
    scores[0][0][M] = Q(1)
    for i, row in enumerate(scores):
        for j, current in enumerate(row):
            if i == j == 0:
                continue
            if i and j:
                current[M] = sum(a * p[s][M] for s, a in enumerate(scores[i - 1][j - 1]))
                current[M] *= substitution[parent[i - 1]][child[j - 1]]
                if parent[i - 1] != child[j - 1]:
                    current[M] *= z
            if j:
                current[I] = (sum(a * p[s][I] for s, a in enumerate(scores[i][j - 1]))
                              * STATIONARY[child[j - 1]] * z)
            if i:
                current[X] = sum(a * p[s][X] for s, a in enumerate(scores[i - 1][j])) * z
    return sum(a * p[s][M] for s, a in enumerate(scores[-1][-1]))


def path_pair_word(p, substitution, parent, child):
    """Literally sum over the finite set of feasible edit paths."""
    def walk(i, j, previous):
        if (i, j) == (len(parent), len(child)):
            return p[previous][M]
        score = Q(0)
        for t, (di, dj) in enumerate(STEPS):
            ni, nj = i + di, j + dj
            if ni > len(parent) or nj > len(child):
                continue
            weight = Q(1)
            if t == M:
                weight = substitution[parent[i]][child[j]]
            elif t == I:
                weight = STATIONARY[child[j]]
            score += p[previous][t] * weight * walk(ni, nj, t)
        return score
    return walk(0, 0, M)


@cache
def words(maximum):
    return tuple(w for n in range(maximum + 1) for w in product(DIGITS, repeat=n))


def edits(x, y):
    dist = list(range(len(y) + 1))
    for i, x_i in enumerate(x, start=1):
        next_dist = [i]
        for j, y_j in enumerate(y, start=1):
            next_dist.append(min(dist[j] + 1, next_dist[-1] + 1,
                                 dist[j - 1] + (x_i != y_j)))
        dist = next_dist
    return dist[-1]


def parameters(seed):
    # Rational algebra tests retain the inequalities obeyed by exp(-time).
    # Independent Decimal tests below evaluate the exponential itself.
    time = Q(1 + seed % 4, 8)
    survival = 1 / (1 + time + time**2)
    rho = Q(1 + seed % 5, 7)
    mixing = Q(1 + seed % 5, 9)
    substitution = ((1 - mixing / 3, mixing / 3),
                    (2 * mixing / 3, 1 - 2 * mixing / 3))
    return (table(time, survival, rho), substitution, survival, rho)


def verify_pairs():
    row_checks = kernel_checks = tilted_checks = 0
    for seed in range(7):
        p, substitution, survival, rho = parameters(seed)
        assert all(sum(row) == 1 and min(row) >= 0 for row in p)
        g, b = transfer(p, substitution, Q(1))
        assert g == ((rho + (1 - rho) * survival, (1 - rho) * (1 - survival)),
                     ((1 - rho) * survival, rho + (1 - rho) * (1 - survival)))
        row = (Q(1), Q(0))
        for n in range(12):
            assert sum(a * x for a, x in zip(row, b)) == row_mass(survival, rho, n)
            row = row_step(row, g)
            row_checks += 1
        for x, y in product(words(3), repeat=2):
            score = pair_word(p, substitution, x, y)
            assert score == path_pair_word(p, substitution, x, y)
            assert stationary_weight(x) * score == (
                stationary_weight(y) * pair_word(p, substitution, y, x))
            kernel_checks += 1
        z = (1 + 1 / p[I][I]) / 2
        g, b = transfer(p, substitution, z)
        for x in words(3):
            row = (Q(1), Q(0))
            for _ in x:
                row = row_step(row, g)
            tilted = sum(a * x for a, x in zip(row, b))
            counts = [(edits(x, y), pair_word(p, substitution, x, y)) for y in words(4)]
            moment = sum(pair_word(p, substitution, x, y, z) for y in words(4))
            assert sum(z**n * prob for n, prob in counts) <= moment <= tilted
            assert sum(prob for _, prob in counts) <= row_mass(survival, rho, len(x))
            for radius in range(4):
                assert sum(prob for n, prob in counts if n > radius) <= tilted / z**(radius + 1)
                tilted_checks += 1
    return row_checks, kernel_checks, tilted_checks


EDGES = ((0, 5), (1, 5), (5, 6), (2, 6), (6, 7), (3, 7), (4, 7))
INTERNAL = (5, 6, 7)


def make_tree(edges, seed):
    params = {frozenset(edge): parameters(seed + j) for j, edge in enumerate(edges)}

    @cache
    def weight(a, b, x, y):
        p, subst, _, _ = params[frozenset((a, b))]
        return pair_word(p, subst, x, y)

    def mass(a, b, n):
        _, _, survival, rho = params[frozenset((a, b))]
        return row_mass(survival, rho, n)

    return weight, mass


def children_lookup(edges, root):
    parent = {root: None}
    children = {}
    queue = [root]
    for a in queue:
        children[a] = []
        for u, v in edges:
            b = v if a == u else u if a == v else None
            if b is not None and b not in parent:
                parent[b] = a
                children[a].append(b)
                queue.append(b)
    return children


def bounds(edges, root, observed, allowed, weight, mass):
    children = children_lookup(edges, root)

    @cache
    def both(a, x):
        lower = upper = Q(1)
        for c in children[a]:
            if c in observed:
                branch_lower = branch_upper = weight(a, c, x, observed[c])
            else:
                branch_lower = Q(0)
                branch_upper = mass(a, c, len(x))
                for y in allowed[c]:
                    w = weight(a, c, x, y)
                    c_low, c_high = both(c, y)
                    branch_lower += w * c_low
                    branch_upper -= w * (1 - c_high)
            assert 0 <= branch_lower <= branch_upper <= 1
            lower *= branch_lower
            upper *= branch_upper
        return lower, upper

    word = observed[root]
    factor = stationary_weight(word)
    return tuple(factor * bound for bound in both(root, word))


def direct(root, observed, allowed, weight):
    children = children_lookup(EDGES, root)
    score = Q(0)
    for words_at_nodes in product(*(allowed[v] for v in INTERNAL)):
        words_on_tree = dict(zip(INTERNAL, words_at_nodes)) | observed
        value = stationary_weight(words_on_tree[root])
        for v, subtree in children.items():
            for c in subtree:
                value *= weight(v, c, words_on_tree[v], words_on_tree[c])
        score += value
    return score


def verify_tree():
    checks = 0
    for seed in range(4):
        weight, mass = make_tree(EDGES, seed)
        observed = {v: tuple((v + i + seed) % 2 for i in range((v + seed) % 3))
                    for v in range(5)}
        maximum = {v: words(3) for v in INTERNAL}
        exact_restricted_score = direct(0, observed, maximum, weight)
        previous_low, previous_high = Q(0), Q(1)
        for maximum_length in range(4):
            allowed = {v: words(maximum_length) for v in INTERNAL}
            lower, upper = bounds(EDGES, 0, observed, allowed, weight, mass)
            assert lower == direct(0, observed, allowed, weight)
            assert previous_low <= lower <= exact_restricted_score <= upper <= previous_high
            for anchor in range(5):
                new_low, new_high = bounds(EDGES, anchor, observed, allowed, weight, mass)
                assert new_low == lower
                assert exact_restricted_score <= new_high
                checks += 1
            previous_low, previous_high = lower, upper
        assert previous_low == exact_restricted_score
    return checks


def verify_exponential():
    checked = 0
    with localcontext() as ctx:
        ctx.prec = 70
        tolerance = D('1e-65')
        for t, rho in product((D('0.001'), D('0.1'), D('1.3'), D('8')),
                             (D(0), D('0.15'), D('0.6'), D('0.97'))):
            survival = (-t).exp()
            p = table(t, survival, rho)
            assert all(abs(sum(row) - 1) < tolerance for row in p)
            assert all(x >= 0 for row in p for x in row)
            g, b = transfer(p, ((D('0.95'), D('0.05')), (D('0.1'), D('0.9'))), D(1))
            row = (D(1), D(0))
            for n in range(12):
                assert abs(sum(a*x for a, x in zip(row, b)) - row_mass(survival, rho, n)) < tolerance
                row = row_step(row, g)
                checked += 1
    return checked


if __name__ == "__main__":
    row, pair, tilt = verify_pairs()
    trees = verify_tree()
    numeric = verify_exponential()
    print(f"Verified {row} exact row identities, {pair} exact branch comparisons, "
          f"{tilt} tilt bounds, {trees} tree brackets, and {numeric} native exponential checks.")
