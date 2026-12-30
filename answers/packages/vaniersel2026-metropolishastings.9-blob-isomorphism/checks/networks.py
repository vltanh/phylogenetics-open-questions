"""Rooted binary network fixtures and their exact semi-directed images."""


def random_network(taxa, reticulations, rng, *, interleave=True):
    """Grow a DAG by splitting and joining current lineages, then suppress the source."""
    if taxa < 1 or reticulations < 0 or taxa + reticulations < 2:
        raise ValueError("The source must have two children")
    live = [0, 0]
    edges = []
    left, joins = taxa + reticulations - 2, reticulations

    def take():
        i = rng.randrange(len(live))
        live[i], live[-1] = live[-1], live[i]
        return live.pop()

    for x in range(1, left + joins + 1):
        if left and (len(live) == 1 or not interleave or rng.randrange(left + joins) < left):
            edges.append((take(), x, False))
            live.extend((x, x))
            left -= 1
        else:
            edges.extend(((take(), x, True), (take(), x, True)))
            live.append(x)
            joins -= 1
    assert len(live) == taxa
    labels = {f"t{i}": 2 * (taxa + reticulations) + i for i in range(taxa)}
    edges.extend((take(), v, False) for v in labels.values())
    (x, dx), (y, dy) = [(v, d) for u, v, d in edges if u == 0]
    assert not (dx and dy and x != y)
    edges = [e for e in edges if e[0] != 0]
    edges.append((y, x, True) if dx else (x, y, dy))
    return {"edges": edges, "leaves": labels}


def exchange_layers(layers):
    """A single blob of rank 2m with 2**m vertex automorphisms."""
    if layers < 1:
        raise ValueError("At least one layer is required")
    p, q = 0, 1
    edges = [(p, q, False)]
    for j in range(layers):
        x, y = 4 * j + 2, 4 * j + 3
        edges.extend((u, v, True) for u in (p, q) for v in (x, y))
        p, q = x + 2, y + 2
        edges.extend(((x, p, False), (y, q, False)))
    return {"edges": edges, "leaves": {"a": p, "b": q}}


def repeated_source(n):
    """A taxon-free source and a chain of digons with identical downstream leaf sets."""
    if n < 1:
        raise ValueError("The chain must be nonempty")
    edges = [(0, 0, True)]
    for v in range(1, 2 * n, 2):
        edges.extend(((v - 1, v, False), (v, v + 1, True), (v, v + 1, True)))
    a = 2 * n + 1
    edges.extend(((2 * n, a, False), (a, a + 1, False), (a, a + 2, False)))
    return {"edges": edges, "leaves": {"a": a + 1, "b": a + 2}}
