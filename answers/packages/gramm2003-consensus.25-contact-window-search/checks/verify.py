"""Check the contact windows and cover reduction against complete ordered injections."""

from functools import cache
from itertools import combinations, product


def reduced(edges):
    vertices = sorted({vertex for edge in edges for vertex in edge})
    rank = {vertex: i for i, vertex in enumerate(vertices)}
    return tuple(sorted((rank[i], rank[j]) for i, j in edges))


def options(source, target, threshold):
    a, b = len(source) - threshold, len(target) - threshold
    return {
        edge: tuple((edge, other) for other in target
                    if all(-2 * a <= v - u <= 2 * b for u, v in zip(edge, other)))
        for edge in source
    }


def order(i, j):
    return (i > j) - (i < j)


def compatible(first, second):
    return all(order(i, u) == order(j, v)
               for i, j in zip(*first) for u, v in zip(*second))


def slot_graph(ordinary):
    slots = [choices if len(choices) == 2 else choices * 2 for choices in ordinary]
    pairs = [(2 * i, 2 * i + 1) for i in range(len(slots))]
    conflicts = [
        (2 * i + b, 2 * j + c)
        for j in range(len(slots)) for i in range(j)
        for b, c in product(range(2), repeat=2)
        if not compatible(slots[i][b], slots[j][c])
    ]
    return tuple(pairs + conflicts)


@cache
def small_cover_size(edges):
    """For replay only, compute cover exactly by unrestricted endpoint branching."""
    if not edges:
        return 0
    u, v = edges[0]
    return 1 + min(small_cover_size(tuple(edge for edge in edges if endpoint not in edge))
                   for endpoint in (u, v))


def via_reduction(source, target, threshold):
    if not threshold:
        return True
    if threshold > min(len(source), len(target)):
        return False
    budget = len(source) - threshold
    domains = options(reduced(source), reduced(target), threshold)
    exceptional = [choices for choices in domains.values() if len(choices) > 2]
    ordinary = [choices for choices in domains.values() if len(choices) <= 2]
    for branch in product(*(choices + (None,) for choices in exceptional)):
        accepted = [choice for choice in branch if choice is not None]
        ignored = len(branch) - len(accepted)
        if ignored > budget or not all(compatible(u, v) for u, v in combinations(accepted, 2)):
            continue
        remaining = [tuple(c for c in choices if all(compatible(c, f) for f in accepted))
                     for choices in ordinary]
        remaining_cost = budget - ignored - remaining.count(())
        if remaining_cost < 0:
            continue
        active = [choices for choices in remaining if choices]
        if small_cover_size(slot_graph(active)) <= len(active) + remaining_cost:
            return True
    return False


def brute_overlap(n, m, source, target):
    best = 0
    target = set(target)
    for length in range(2, min(n, m) + 1):
        for used_source in combinations(range(n), length):
            for used_target in combinations(range(m), length):
                mapping = dict(zip(used_source, used_target))
                best = max(best, sum(i in mapping and j in mapping
                                     and (mapping[i], mapping[j]) in target for i, j in source))
    return best


def all_maps(n):
    possible = list(combinations(range(n), 2))
    return [tuple(edge for edge, use in zip(possible, picks) if use)
            for picks in product((False, True), repeat=len(possible))]


def check_all_small_maps():
    count = 0
    exceptional_cases = 0
    for n, m in ((2, 4), (3, 4), (4, 4)):
        for source, target in product(all_maps(n), all_maps(m)):
            optimum = brute_overlap(n, m, source, target)
            for threshold in range(1, min(len(source), len(target)) + 2):
                assert via_reduction(source, target, threshold) == (optimum >= threshold), (
                    source, target, threshold, optimum)
                if threshold <= min(len(source), len(target)):
                    domains = options(reduced(source), reduced(target), threshold)
                    exceptional_cases += any(len(choices) > 2 for choices in domains.values())
                count += 1
    print(f"{count} exact threshold checks against complete injections ({exceptional_cases} with branching)")


def check_mixed_structure():
    for k in range(1, 6):
        length = 2 * k + 2
        edges = [(a * length + b, length ** 2 + b * length + a)
                 for a in range(length) for b in range(length)]
        assert len(set(i for edge in edges for i in edge)) == 2 * length ** 2
        assert all(abs(i - p) > 2 * k or abs(j - q) > 2 * k
                   for (i, j), (p, q) in combinations(edges, 2))
        assert any(i < p < j < q for (i, j), (p, q) in combinations(edges, 2))
        assert any(i < p < q < j for (i, j), (p, q) in combinations(edges, 2))
    print("5 mixed crossing/nesting constructions passed")


if __name__ == "__main__":
    check_all_small_maps()
    check_mixed_structure()
