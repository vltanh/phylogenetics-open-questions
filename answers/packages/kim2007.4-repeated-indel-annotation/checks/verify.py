"""Independent checks against raw inheritance identities and ordinary clock paths."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product

from model import (Edge, cap_tail_bounded, exp_interval, likelihood_bracket, neighbors,
                   poisson_weights, prune, yule_tail_bound)


def observed_labels(leaves):
    """Record leaf equivalence and retain the raw-ID to label map."""
    seen = {}
    out = {}
    for node, word in sorted(leaves.items()):
        row = []
        for token in word:
            if token not in seen:
                seen[token] = len(seen) + 1
            row.append(seen[token])
        out[node] = tuple(row)
    return tuple(out.items()), seen


def primitive_paths(edge, start, cap, ticks, marked):
    """Unaggregated clock paths. Every newborn gets a fresh physical identity."""
    def visit(word, step, weight, monomial):
        if step == ticks:
            yield word, weight, monomial
            return
        rate = F(edge.clock(cap))
        if rate == 0:
            yield from visit(word, ticks, weight, monomial)
            return
        n = len(word)
        events = []
        for slot in range(n + 1):
            for length, lam in enumerate(edge.insert, 1):
                if lam:
                    born = tuple((edge.child, step, slot, off) for off in range(length))
                    events.append((lam, word[:slot] + born + word[slot:], "I"))
        for at in range(n):
            for length, mu in enumerate(edge.delete, 1):
                if mu and at + length <= n:
                    events.append((mu, word[:at] + word[at + length:], "D"))
        no_event = 1 - sum(prob for prob, _, _ in events) / rate
        if no_event:
            yield from visit(word, step + 1, weight * no_event, monomial)
        for prob, new, kind in events:
            if len(new) <= cap:
                yield from visit(new, step + 1, weight * prob / rate, monomial * marked.get(kind, 1))

    yield from visit(start, 0, F(1), F(1))


def literal_tree(edges, sizes, cap, ticks, markers=None):
    """Enumerate marked tree samples in topological order before observing the leaves."""
    markers = markers or {}
    parents = {edge.parent for edge in edges}

    def visit(index, words, probability):
        if index == len(edges):
            data, label_map = observed_labels({node: word for node, word in words.items()
                                               if node not in parents})
            tags_at = {node: tuple(label_map.get(token, 0) for token in word)
                       for node, word in words.items()}
            yield data, tags_at, probability
            return
        edge = edges[index]
        for end, mass, marker in primitive_paths(edge, words[edge.parent], cap, ticks[edge],
                                                markers.get(edge, {})):
            yield from visit(index + 1, {**words, edge.child: end}, probability * mass * marker)

    for length, probability in sizes.items():
        if length <= cap:
            start = tuple((0, 0, i, 0) for i in range(length))
            yield from visit(0, {0: start}, probability)


def make_edges(pairs, insert=(F(1, 2),), delete=(F(1, 3),)):
    return tuple(Edge(a, b, F(1, 8), insert, delete) for a, b in pairs)


def fixed_weights(ticks):
    return {e: (0,) * n + (1,) for e, n in ticks.items()}


def test_tree_quotient():
    distinct = annotations = marked_checks = 0
    stars = make_edges(((0, 1), (0, 2)))
    nested = make_edges(((0, 1), (0, 2), (1, 3), (1, 4)),
                        insert=(F(1, 2), F(1, 7)), delete=(F(1, 3), F(1, 9)))
    for edges, cap, root_options in ((stars, 2, (0, 1, 2)), (nested, 3, (0, 1))):
        for size in root_options:
            root = {size: F(1)}
            for values in product(range(2), repeat=len(edges)):
                ticks = dict(zip(edges, values))
                weight = fixed_weights(ticks)
                marker = {edges[-1]: {"I": F(1, 4), "D": F(2, 3)}}
                by_msa = defaultdict(F)
                capped_annotation = defaultdict(F)
                strict_msa = defaultdict(F)
                prefixes = 0
                for data, tags_at, mass in literal_tree(edges, root, cap, ticks):
                    by_msa[data] += mass
                    c = min(tag for _, row in data for tag in row) if any(row for _, row in data) else 1
                    # Exact positive/negative presence at the root, including extinct side copies.
                    at = any(tag == c for tag in tags_at[0])
                    capped_annotation[data, at] += mass
                    if all(tuple(t for t in row if t) == tuple(sorted(t for t in row if t))
                           for row in tags_at.values()):
                        strict_msa[data] += mass
                    prefixes += 1
                assert prefixes
                for data, expected in by_msa.items():
                    opts = edges, dict(data), root, cap, weight
                    assert prune(*opts) == expected
                    assert prune(*opts, retain_side_tags=True) == expected
                    distinct += 1
                    for bit in (False, True):
                        sample = ((1,), ()) if bit else ((), (1,))
                        value = prune(*opts, retain_side_tags=True, constraints={0: sample})
                        assert value == capped_annotation[data, bit]
                        annotations += 1
                    if all(row == tuple(sorted(row)) for _, row in data):
                        assert prune(*opts, sorted_tags=True) == strict_msa[data]
                marked_msa = defaultdict(F)
                for data, _, mass in literal_tree(edges, root, cap, ticks, marker):
                    marked_msa[data] += mass
                for data, expected in marked_msa.items():
                    assert prune(edges, dict(data), root, cap, weight, event_weights=marker) == expected
                    marked_checks += 1
    print(f"{distinct} full and quotient likelihoods, {annotations} annotation constraints, "
          f"and {marked_checks} marking evaluations agree with raw-token enumeration")


def test_nested_event():
    left, right = edges = make_edges(((0, 1), (0, 2)),
                                    insert=(F(0), F(2)), delete=(F(0), F(3)))
    obs = {1: (1,), 2: (1,)}
    root, cap = {1: F(1)}, 3
    ticks = {left: 0, right: 2}
    weights = fixed_weights(ticks)
    rate = right.clock(cap)
    first_noop = 1 - right.physical_exit(1) / rate
    no_changes = first_noop ** 2
    # Either flank inserts two symbols and deletes that just-inserted block.
    nested = F(2) * F(2, rate) * F(3, rate)
    assert prune(edges, obs, root, cap, weights) == no_changes + nested
    assert prune(edges, obs, root, cap, weights,
                 event_weights={right: {"I": 0, "D": 0}}) == no_changes
    # An erased inherited tag is impossible when the same leaf column needs that tag.
    assert ((0,), "D") not in neighbors((1, 0, 0), frozenset((1,)), right, cap, rate)
    # An impossible leaf row would need an absent origin before the split.
    assert prune(edges, obs, {0: F(1)}, cap, weights) == 0
    print(f"A same-branch insertion-deletion pair adds {nested} scaled mass with identical leaves")


def test_extinct_side_tag():
    stem, side, leaf = edges = make_edges(((0, 1), (0, 2), (1, 3)))
    obs = {2: (), 3: (1,)}
    root, cap = {1: F(1)}, 2
    # At node 1 the inherited tag persists; the side branch must lose its copy.
    clock_weights = fixed_weights({stem: 0, side: 1, leaf: 0})
    expected = F(1, 3) / side.clock(cap)
    assert prune(edges, obs, root, cap, clock_weights) == expected
    assert prune(edges, obs, root, cap, clock_weights, retain_side_tags=True,
                 constraints={1: ((1,), ())}) == expected
    assert prune(edges, obs, root, cap, clock_weights, retain_side_tags=True,
                 constraints={1: ((), (1,))}) == 0
    print("The original tag is preserved on its carrier path and can be deleted in a side branch")


def test_order_at_nodes():
    side, leaf = edges = make_edges(((0, 1), (0, 2)))
    obs = {1: (2,), 2: (1,)}
    weights = fixed_weights({side: 0, leaf: 2})
    # The new tag can precede or follow the doomed inherited token,
    # or it can be inserted after the inherited token has been deleted.
    expected = 3 * leaf.insert[0] * leaf.delete[0] / leaf.clock(2) ** 2
    assert expected == F(18, 169)
    assert prune(edges, obs, {1: F(1)}, 2, weights, sorted_tags=True) == expected
    print("Ordered node states permit an intermediate word with reversed tags")


def test_certificates():
    edges = make_edges(((0, 1), (0, 2)))
    obs, root = {1: (1,), 2: (1,)}, {1: F(1)}
    old = None
    for cap in (3, 5, 7):
        ticks = {edge: cap + 1 for edge in edges}
        low, high, gap = likelihood_bracket(edges, obs, root, cap, ticks, exp_terms=30)
        assert 0 < low <= high <= 1
        if old:
            assert old[0] <= low <= old[1]
            assert high <= old[1]
            assert gap < old[2]
        old = low, high, gap
    assert old[2] < F(1, 10000)
    exact = (1 - F(1, 2)) ** 3 * (1 + 3 * F(1, 2))  # P[NB(3,1/2) <= 1]
    assert yule_tail_bound(2, 3, 1, F(1, 2)) == 1 - exact
    assert cap_tail_bounded(edges, obs, {8: F(1)}, 7, 30) == 1
    z, zz = exp_interval(F(0), 1)
    assert z == zz == 1
    assert poisson_weights(edges[0], 2, 0) == (F(1),)
    scale = 10 ** 9
    left = (old[0] * scale).__floor__()
    right = (old[1] * scale).__ceil__()
    assert (left, right) == (720147509, 720147887)
    print(f"Outward-rounded certificate: [0.{left:09d}, 0.{right:09d}]")


if __name__ == "__main__":
    test_tree_quotient()
    test_nested_event()
    test_extinct_side_tag()
    test_order_at_nodes()
    test_certificates()
