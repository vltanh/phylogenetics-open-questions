from itertools import combinations_with_replacement

from refine import binary_hosts, dlt, refinements, soft_score


def binary_genes(g):
    if isinstance(g, str):
        yield g
        return
    for shape in refinements((1 << len(g)) - 1):
        def expand(v):
            if isinstance(v, int):
                yield from binary_genes(g[v])
            else:
                for a in expand(v[0]):
                    for b in expand(v[1]):
                        yield a, b
        yield from expand(shape)


def main():
    assert [len(list(refinements((1 << d) - 1))) for d in range(2, 6)] == [1, 3, 15, 105]
    graph = {s: s for s in "abcd"}
    graph.update(root=("speciation", "donor", "b", "c", "d"), donor=("donor", "a", "b"))
    genes = [("a", ("b", "c", "d"), ("a", "b")), *combinations_with_replacement("abcd", 4)]
    for g in genes:
        baseline = min(dlt.score(gg, ss, "root") for gg in binary_genes(g) for ss in binary_hosts(graph))
        assert soft_score(g, graph, "root") == baseline
    print(f"{len(genes)} soft scores agree with exhaustive pairs of binary refinements")


if __name__ == "__main__":
    main()
