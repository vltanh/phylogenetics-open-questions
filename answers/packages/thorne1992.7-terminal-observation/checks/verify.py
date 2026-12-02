"""Compare the recurrence with complete-path enumeration and a cyclic closed form."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product

from terminal_observation import FullEdge, combine, crop_observer, forward_backward, full_observer


def explicit_crops(source, observer):
    def visit(i, state, keeps, weight):
        if i == len(source):
            yield keeps, weight
            return
        for target, keep, factor in observer[1](state, source[i]):
            if factor:
                yield from visit(i + 1, target, keeps + (keep,), weight * factor)

    for state, weight in enumerate(observer[0]):
        if weight:
            yield from visit(0, state, (), weight)


def enumerate_finite(initial, stops, full_edges, observers):
    """Enumerate latent source paths first and independently crop each full string."""
    indexed = defaultdict(list)
    for edge in full_edges:
        indexed[edge.origin].append(edge)

    def full_walk(state, path, weight):
        if stops[state]:
            yield path, weight * stops[state]
        for edge in indexed[state]:
            assert state < edge.target
            yield from full_walk(edge.target, path + [edge.letters], weight * edge.weight)

    masses = defaultdict(Q)
    counts = defaultdict(lambda: [defaultdict(Q), defaultdict(Q)])
    for state, weight in enumerate(initial):
        if not weight:
            continue
        for path, path_weight in full_walk(state, [], weight):
            full = [tuple(column[tape] for column in path if column[tape] is not None)
                    for tape in range(2)]
            for left, right in product(*(explicit_crops(seq, obs)
                                         for seq, obs in zip(full, observers, strict=True))):
                mass = path_weight * left[1] * right[1]
                crop = (iter(left[0]), iter(right[0]))
                x, y = [], []
                labels = []
                for a, b in path:
                    keep_a = a is not None and next(crop[0])
                    keep_b = b is not None and next(crop[1])
                    if keep_a:
                        x.append(a)
                        labels.append((0, len(x), "paired" if keep_b else
                                       "absent" if b is None else "censored"))
                    if keep_b:
                        y.append(b)
                        labels.append((1, len(y), "paired" if keep_a else
                                       "absent" if a is None else "censored"))
                pair = ("".join(x), "".join(y))
                masses[pair] += mass
                for tape, position, status in labels:
                    counts[pair][tape][position, status] += mass
    return masses, counts


def verify_finite():
    letters = (("A", "A"), ("A", None), (None, "B"), ("B", "A"), ("B", "B"))
    edges = [FullEdge(s, s + 1, pair, Q(index + 1, 20))
             for s in range(3) for index, pair in enumerate(letters)]
    initial = [1, 0, 0, 0]
    stop = [Q(1, 4)] * 3 + [1]
    observers = [full_observer(), crop_observer(Q(1, 2), Q(1, 3)),
                 crop_observer(Q(2, 3), Q(1, 4))]
    strings = ["".join(sequence) for length in range(4) for sequence in product("AB", repeat=length)]
    checked = 0
    for a, b in product(observers, repeat=2):
        model = combine(initial, stop, edges, (a, b))
        masses, counts = enumerate_finite(initial, stop, edges, (a, b))
        assert sum(masses.values()) == 1
        for x, y in product(strings, repeat=2):
            actual, posterior = forward_backward(*model, x, y)
            assert actual == masses[x, y], (x, y, actual, masses[x, y])
            if actual:
                assert posterior == tuple({key: value / actual for key, value in c.items()}
                                          for c in counts[x, y]), (x, y, posterior)
            else:
                assert posterior is None
            checked += 1
    return checked


def verify_silent_cycle():
    # Full path emits (A,A) geometrically many times; each side retains nothing.
    # The entire probability is a silent geometric series times the stop weight.
    drop = (1,), lambda _state, _letter: [(0, False, 1)]
    model = combine([1], [Q(1, 5)], [FullEdge(0, 0, ("A", "A"), Q(4, 5))], (drop, drop))
    assert forward_backward(*model, "", "") == (Q(1), ({}, {}))
    assert forward_backward(*model, "A", "") == (Q(0), None)

    # Tape 2 is fully observed. Its reported residues can be separated by
    # geometrically many silent transitions.
    mixed = combine([1], [Q(1, 4)], [FullEdge(0, 0, ("A", "A"), Q(1, 4)),
                                   FullEdge(0, 0, ("A", None), Q(1, 2))], (drop, full_observer()))
    for k in range(8):
        lik, posterior = forward_backward(*mixed, "", "A" * k)
        assert lik == Q(1, 2) ** (k + 1)
        assert posterior == ({}, {(i, "censored"): Q(1) for i in range(1, k + 1)})


def verify_nonidentifiability():
    results = []
    for p, q in ((Q(1, 2), Q(1, 2)), (Q(1, 3), Q(3, 4))):
        suffix_crop = (1, 0, 0), lambda state, letter: (
            [(1, True, 1)] if state == 0 else
            [(2, True, q), (2, False, 1 - q)] if state == 1 else [(2, False, 1)]
        )
        model = combine([1, 0, 0], [0, 0, 1],
                        [FullEdge(0, 1, ("A", "A"), Q(1)),
                         FullEdge(1, 2, ("B", "B"), p),
                         FullEdge(1, 2, ("B", None), 1 - p)],
                        (full_observer(), suffix_crop))
        lik, posterior = forward_backward(*model, "AB", "A")
        assert lik == Q(3, 4)
        assert forward_backward(*model, "AB", "AB")[0] == Q(1, 4)
        results.append(posterior[0][2, "censored"])
    assert results == [Q(1, 3), Q(1, 9)]


if __name__ == "__main__":
    print(f"{verify_finite()} model-observation cases matched exhaustive enumeration.")
    verify_silent_cycle()
    print("10 cyclic or impossible observations matched closed forms.")
    verify_nonidentifiability()
    print("Two observationally identical models give censoring probabilities 1/3 and 1/9.")
