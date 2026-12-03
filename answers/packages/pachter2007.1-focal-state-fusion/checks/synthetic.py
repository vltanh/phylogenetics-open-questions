"""Simulated focal states and informant sequences without an MSA."""

from itertools import product

from focal_fusion import (Chain, MarkovLaw, Q, best_supported, collapse, fuse_exact,
                          marginal_map, markov_certificate, markov_map, markovize)


def pair_lattice(n, m, companion_only):
    """Condition an iid emitting pair HMM on a^n and b^m."""
    coords = list(product(range(n + 1), range(m + 1)))
    index = {point: j for j, point in enumerate(coords)}
    edges = []
    events = [(1, 0, 0), (1, 1, 1)]
    if companion_only:
        events.append((0, 1, None))
    probability = Q(1, 2 * len(events))
    for i, j in coords:
        for a, b, z in events:
            nxt = i + a, j + b
            if nxt in index:
                edges.append((index[i, j], index[nxt], probability, z))
    edges.append((index[n, m], len(coords), Q(1, 2), None))
    return tuple(i for i, _ in coords) + (n,), edges


def path_law(weights):
    """Encode an explicit test law as a prefix-tree weighted automaton."""
    n = len(next(iter(weights)))
    prefixes = [((),)]
    layers = []
    for i in range(n):
        new = tuple(w for w in product(range(2), repeat=i + 1))
        layer = tuple(tuple(tuple(Q(q == (*p, z)) for q in new)
                            for p in prefixes[-1]) for z in range(2))
        layers.append(layer)
        prefixes.append(new)
    return Chain((Q(1),), tuple(layers), tuple(weights[w] for w in prefixes[-1]))


def fair_prior(n):
    initial = (Q(1, 2), Q(1, 2))
    return MarkovLaw(initial, ((initial, initial),) * (n - 1))


def parity_source(sign):
    # Fair focal prior, then a binary informant with conditional probability
    # (1 + sign * 4/5 * parity(z))/2 of its observed sign.
    return path_law({w: (1 + Q(4, 5) * sign * (-1) ** sum(w)) / 8
                     for w in product(range(2), repeat=3)})


def biased_source():
    probabilities = ((Q(1, 2), Q(1, 2)), (Q(1, 4), Q(3, 4)), (Q(1, 5), Q(4, 5)))
    return MarkovLaw(probabilities[0], tuple((row, row) for row in probabilities[1:])).lift()


def main():
    coords, edges = pair_lattice(3, 1, companion_only=False)
    pair = collapse(coords, edges, 0, len(coords) - 1, 2)
    completion = markovize(*pair.marginals())
    print(f"fixed informant count, Markov certificate={markov_certificate(pair)[0]}")
    print(f"impossible focal 000 has Markov-completed mass {completion.weight((0, 0, 0))}")
    for sign in (1, -1):
        fused, fast = fuse_exact((parity_source(sign), biased_source()), fair_prior(3))
        exact = marginal_map(fused)
        print(f"parity sign {sign}, Markov fast path={fast}, exact MAP={exact[1]}, "
              f"supported state decoder={best_supported(fused, 'state')[1]}")
    pure = biased_source()
    fused, fast = fuse_exact((pure, pure), fair_prior(3))
    print(f"Markov models, fast path={fast}, exact MAP={markov_map(fused)[1]}")


if __name__ == "__main__":
    main()
