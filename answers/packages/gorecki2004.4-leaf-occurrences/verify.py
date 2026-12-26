"""Compare the DAG scores with an explicit enumeration of all unfolded-tree scenarios."""

from functools import reduce
from itertools import product
from random import Random

from occurrences import score


def example():
    graph = {s: s for s in "abcdef"}
    graph.update(root=("speciation", "bc", "rest"), bc=("speciation", "b", "c"),
                 rest=("speciation", "d1", "de"), d1=("donor", "af", "de"),
                 af=("speciation", "d2", "f"), d2=("donor", "a", "bc"),
                 de=("speciation", "d", "e"))
    return graph, reduce(lambda a, b: (a, b), "abcdef")


def all_scenarios(gene, graph, root, costs, rule):
    # Each tuple of child indices identifies one occurrence in the explicit unfolding.
    nodes, destinations = {}, {}

    def unfold(s, path):
        entry = graph[s]
        nodes[path] = entry
        if isinstance(entry, str):
            destinations.setdefault(entry, []).append(path)
        else:
            for child in range(2):
                unfold(entry[child + 1], path + (child,))

    def score_at(g, choices):
        if isinstance(g, str):
            return next(choices), (0, 0, 0)
        a, counts_a = score_at(g[0], choices)
        b, counts_b = score_at(g[1], choices)
        n = 0
        while n < min(len(a), len(b)) and a[n] == b[n]:
            n += 1
        lca = a[:n]
        dup = int(lca in (a, b))
        loss = hgt = 0
        for endpoint in (a, b):
            for i in range(n, len(endpoint)):
                donor = nodes[endpoint[:i]][0] == "donor"
                horizontal = donor and endpoint[i] == 1
                hgt += horizontal
                if i > n or dup:
                    loss += not donor or (horizontal and (i > n or rule == "2018"))
        return lca, tuple(x + y + z for x, y, z in zip(counts_a, counts_b, (dup, loss, hgt)))

    def leaves(g):
        if isinstance(g, str):
            yield g
        else:
            yield from leaves(g[0])
            yield from leaves(g[1])

    unfold(root, ())
    labels = list(leaves(gene))
    for assignment in product(*(destinations[g] for g in labels)):
        _, counts = score_at(gene, iter(assignment))
        yield sum(a * b for a, b in zip(costs, counts)), counts, tuple(
            label for label, path in zip(labels, assignment)
            if any(nodes[path[:i]][0] == "donor" and path[i] == 1 for i in range(len(path))))


def main():
    graph, gene = example()
    printed = [18, 17, 22, 14, 20, 19, 24, 13, 20, 19, 24, 16, 22, 21, 26, 15]
    # Table 2 orders the four transfer choices by the bits b,c,d,e.
    table = {}
    for cost, counts, transferred in all_scenarios(gene, graph, "root", (1, 1, 1), "2018"):
        index = sum(1 << "bcde".index(label) for label in transferred)
        table[index] = cost, counts
    assert [table[i][0] for i in range(16)] == printed
    print("All 16 published scenario scores reproduced.")
    assert min(table.values()) == (13, (2, 8, 3))
    assert score(gene, graph, "root", loss_rule="2018") == 13
    assert score(gene, graph, "root", loss_rule="2004") == 12
    rng = Random(2004)
    for _ in range(175):
        pool = list(rng.choices("abcdef", k=rng.randint(2, 7)))
        while len(pool) > 1:
            a = pool.pop(rng.randrange(len(pool)))
            b = pool.pop(rng.randrange(len(pool)))
            pool.append((a, b))
        costs = tuple(rng.randrange(4) for _ in range(3))
        for rule in ("2004", "2018"):
            optimum = min(c for c, *_ in all_scenarios(pool[0], graph, "root", costs, rule))
            assert score(pool[0], graph, "root", costs, loss_rule=rule) == optimum
    print("350 repeated-label/weight/convention oracle comparisons passed.")


if __name__ == "__main__":
    main()
