"""Rational certificates and small exact tree checks. Requires Python 3.10+."""

from collections import Counter
from fractions import Fraction
from itertools import product

FOUR_PATTERNS = ("CCCC", "ACCC", "CCAA")
FIVE_PATTERNS = ("CCCCC", "CCCAC", "ACACC")
FIVE_EDGES = ((0, 7), (1, 6), (2, 5), (3, 6), (4, 7), (5, 6), (5, 7))
OLD_WORDS = ("CCACC", "CCCCC", "CCACCA", "CCCCA")


def quartet_edges(partner):
    return tuple((i, 4 if i in (0, partner) else 5) for i in range(4)) + ((4, 5),)


def corners(edges, pattern):
    result = []
    for copy in product((False, True), repeat=len(edges)):
        component = list(range(len(edges) + 1))
        for chosen, (u, v) in zip(copy, edges):
            if chosen:
                left, right = component[u], component[v]
                component = [left if i == right else i for i in component]
        observed = {(component[i], letter) for i, letter in enumerate(pattern)}
        count = len({region for region, _ in observed})
        result.append(4 ** (len(pattern) - count) if count == len(observed) else 0)
    return tuple(result)


def scaled_score(values):
    constant, singleton, split = values
    return constant**3 * singleton * split


def midpoint_children(site, bit):
    left = [0] * len(site)
    right = [0] * len(site)
    for i in range(len(site)):
        if i & bit:
            continue
        j = i | bit
        left[i] = 2 * site[i]
        right[j] = 2 * site[j]
        left[j] = right[i] = site[i] + site[j]
    return tuple(left), tuple(right)


def box_certificate(edges, patterns, stop, depth_limit):
    dimensions = len(edges)
    # Four leaves use 256 for each site; 5 leaves use four times that.
    scale = 4 ** (5 * (len(patterns[0]) - 4))
    stack = [(0, tuple(corners(edges, p) for p in patterns))]
    histogram = Counter()
    largest = Fraction(0)
    while stack:
        depth, sites = stack.pop()
        value = Fraction(scaled_score(map(max, sites)), scale << (5 * depth))
        if value < stop:
            histogram[depth] += 1
            largest = max(largest, value)
            continue
        assert depth < depth_limit
        bit = 1 << (dimensions - 1 - depth % dimensions)
        left, right = zip(*(midpoint_children(site, bit) for site in sites))
        stack.extend(((depth + 1, left), (depth + 1, right)))
    return histogram, largest


def certificate_checks():
    for alternative in (2, 3):
        counts, score = box_certificate(quartet_edges(alternative), FOUR_PATTERNS, 750000, 8)
        assert counts == {2: 1, 3: 3, 4: 4, 5: 2, 6: 1, 7: 4, 8: 4}
        assert score == 702464
    counts, score = box_certificate(FIVE_EDGES, FIVE_PATTERNS, 700000, 12)
    assert counts == {2: 1, 3: 2, 4: 3, 5: 7, 6: 5, 7: 1, 9: 1, 10: 2, 11: 6, 12: 4}
    assert score == 640000

    fit = (Fraction(3, 4), *(Fraction(255, 256),) * 3, Fraction(3, 4))
    weights = [Fraction(1)]
    for coefficient in fit:
        weights = [weight * t for weight in weights for t in (1 - coefficient, coefficient)]
    values = [sum(w * v for w, v in zip(weights, corners(quartet_edges(1), p)))
              for p in FOUR_PATTERNS]
    assert scaled_score(values) > 764000

    # Use the independent copy event for arbitrarily many clones.
    for k in (1, 2, 5, 23, 124, 996):
        bound = 1 - 12 * k * Fraction(1, 300 * k)
        assert bound == Fraction(24, 25) and 764000 * bound == 733440


def neighbors(edges):
    graph = {x: set() for edge in edges for x in edge}
    for u, v in edges:
        graph[u].add(v)
        graph[v].add(u)
    return graph


def trees(n):
    """Subdivide each edge of every preceding labeled binary tree."""
    if n == 3:
        yield frozenset((i, -1) for i in range(3))
        return
    for tree in trees(n - 1):
        for u, v in tree:
            center = 2 - n
            yield (tree - {(u, v)}) | {(u, center), (v, center), (n - 1, center)}


def has_cherry(graph, a, c):
    return graph[a] == graph[c]


def path(graph, u, v, parent=None):
    if u == v:
        return [u]
    for next_vertex in graph[u] - {parent}:
        result = path(graph, next_vertex, v, u)
        if result:
            return [u, *result]
    return []


def ac_quartet(graph):
    return set(path(graph, 0, 2)).isdisjoint(path(graph, 1, 3))


def clone_on_pendant(graph, clone):
    spine = set(path(graph, 0, 2))
    other = set(path(graph, 1, 3))
    linking_path = min(
        (path(graph, u, w) for u, w in product(spine, other)),
        key=len,
    )
    connection = linking_path[0]
    attach = next(w for w in path(graph, clone, 0) if w in spine)
    return attach != connection


def site_score(graph, observations):
    def run(u, parent, letter):
        if u >= 0:
            return int(letter != observations[u])
        return sum(min((letter != child) + run(v, u, child) for child in "AC")
                   for v in graph[u] - {parent})
    return min(run(-1, None, char) for char in "AC")


def topology_checks():
    checked = 0
    for n in range(4, 8):
        for edges in trees(n):
            graph = neighbors(edges)
            checked += 1
            if has_cherry(graph, 0, 2):
                scores = []
                for skip in range(6):
                    shortened = OLD_WORDS[2][:skip] + OLD_WORDS[2][skip + 1 :]
                    leaves = OLD_WORDS[:2] + (shortened, OLD_WORDS[3]) + ("CCCCC",) * (n - 4)
                    scores.append(sum(site_score(graph, column) for column in zip(*leaves)))
                assert scores == [4, 4, 3, 3, 3, 2]
            elif ac_quartet(graph):
                assert any(clone_on_pendant(graph, clone) for clone in range(4, n))
    assert checked == 3 + 15 + 105 + 945
    return checked


if __name__ == "__main__":
    certificate_checks()
    print(f"Verified {topology_checks():,} labeled trees through seven leaves,")
    print("two exact 19-box quartet bounds, and the 32-box five-taxon bound.")
