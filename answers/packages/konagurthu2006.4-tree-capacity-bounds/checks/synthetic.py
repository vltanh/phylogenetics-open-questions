"""Fixed star and fixed tree-derived weights on artificial symbols."""

from itertools import combinations

from tree_capacity import Objective, fair_proportion, incremental, unit_cost


def quartet():
    alphabet = "ABCD"
    matrix = unit_cost(alphabet)
    return Objective(tuple(alphabet), alphabet, tuple((4, i, matrix) for i in range(4)))


def main():
    star = quartet()
    for limit in (1, 2, 3):
        table, _, _ = incremental(star, max_projection=limit)
        print(f"quartet {limit=} optimum={table.optimum} reached={len(table.forward)} "
              f"first-only={(1, 0, 0, 0) in table.forward}")

    rows = ("ACC", "ACC", "TCT", "ATCT")
    alphabet = "ACT"
    matrix = unit_cost(alphabet, gap=2)
    star = tuple((4, i, matrix) for i in range(4))
    objective = Objective(rows, alphabet, edges=star)
    tree, _, _ = incremental(objective)
    pair = Objective(rows, alphabet, pair_terms={p: matrix for p in combinations(range(4), 2)})
    sp, _, _ = incremental(pair)
    print(f"tree optimum={tree.optimum}, SP optimum={sp.optimum}, "
          f"tree scoring of SP solution={objective.score(sp.path)}, "
          f"SP scoring of tree solution={pair.score(tree.path)}")

    lengths = ((4, 0, 1), (4, 1, 2), (4, 2, 3), (4, 3, 4))
    weights = fair_proportion(len(rows), 4, lengths)
    terms = {p: {ab: weights[p[0]] * weights[p[1]] * value for ab, value in matrix.items()}
             for p in combinations(range(4), 2)}
    hybrid = Objective(rows, alphabet, edges=star, pair_terms=terms)
    solution, _, _ = incremental(hybrid)
    print(f"hybrid weights={weights} optimum={solution.optimum}")


if __name__ == "__main__":
    main()
