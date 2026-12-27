"""Check triple-set recognition against labelled networks, including unrealizable inputs."""

from itertools import combinations, permutations

from enumerate_networks import Network
from recognition import isomorphic, solve, triple
from verify import triples_by_ancestor_paths


def database(layer, n):
    laws = {}
    for net in layer:
        rows = triples_by_ancestor_paths(net)
        assert rows == net.triples
        for order in permutations(range(n)):
            rename = lambda x: order[x] if x >= 0 else x
            key = frozenset(triple(order[a], order[b], order[c]) for a, b, c in rows)
            graph = {rename(x): {rename(y) for y in kids} for x, kids in net.adj[0].items()}
            if key in laws:
                assert isomorphic(graph, laws[key])
            else:
                laws[key] = graph
    return laws


def verify(n, rows, laws):
    try:
        graph = solve(range(n), rows)
    except ValueError:
        assert rows not in laws, ("false rejection", n, rows)
    else:
        assert rows in laws, ("false acceptance", n, rows)
        assert isomorphic(graph, laws[rows]), ("wrong network", n, rows)


def main():
    layer = [Network(1, ())]
    for n in range(1, 6):
        if n > 1:
            layer = list({x.unlabelled_code: x for smaller in layer
                          for x in smaller.augment() if x.valid()}.values())
        laws = database(layer, n)
        possible = sorted({triple(*row) for row in permutations(range(n), 3)})
        if n <= 4:
            for r in range(len(possible) + 1):
                for entries in combinations(possible, r):
                    verify(n, frozenset(entries), laws)
        else:
            for rows in laws:
                verify(n, rows, laws)
                for entry in possible:
                    verify(n, rows ^ {entry}, laws)
        print(f"PASS labelled realizability for {n} leaves", flush=True)


if __name__ == "__main__":
    main()
