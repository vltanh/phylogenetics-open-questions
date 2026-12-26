"""Compare row-pair witnesses to a direct oracle, including several tree decompositions."""
from itertools import combinations, product
from random import Random

from solve import clean, compatible, degree_bound, perfect_solutions, solve_affine, solve_decomposition, solve_private


def genotype(a, b):
    return tuple(x if x == y else 2 for x, y in zip(a, b))


def four_gamete(haplotypes, width):
    return all(len({(h[i], h[j]) for h in haplotypes}) < 4
               for i, j in combinations(range(width), 2))


def oracle(rows, width, perfect):
    ordered = list(product((0, 1), repeat=width))
    all_pairs = [list((a, b) for i, a in enumerate(ordered) for b in ordered[i:]
                      if genotype(a, b) == row) for row in rows]
    phases = set()
    optimum = None
    for decision in product(*all_pairs):
        haplotypes = {h for p in decision for h in p}
        if perfect and not four_gamete(haplotypes, width):
            continue
        phases.add(decision)
        optimum = len(haplotypes) if optimum is None else min(optimum, len(haplotypes))
    return phases, optimum


def decomposition(rows):
    complete = {
        i: {j for j, other in enumerate(rows) if j != i and compatible(row, other)}
        for i, row in enumerate(rows)
    }
    index = {}
    bags, attachments = [], []
    while complete:
        chosen = min(complete, key=lambda i: (len(complete[i]), i))
        adjacent = complete.pop(chosen)
        index[chosen] = len(bags)
        bags.append(adjacent | {chosen})
        attachments.append(adjacent)
        for i in adjacent:
            complete[i].update(adjacent - {i})
            complete[i].discard(chosen)
    edges = [(i, min(index[v] for v in attachment) if attachment else len(bags))
             for i, attachment in enumerate(attachments)]
    return [*bags, set()], edges


def value(rows, width, witness, perfect):
    if witness is None:
        return None
    assert all(any(genotype(a, b) == row for a in witness for b in witness) for row in rows)
    if perfect:
        assert four_gamete(witness, width)
    return len(witness)


def run(matrix):
    rows, width = clean(matrix)
    phases, optimum = oracle(rows, width, True)
    result = {tuple(tuple(sorted(pair)) for pair in pairs) for pairs in perfect_solutions(rows)}
    assert result == phases, (rows, result, phases)
    assert len(phases) <= 1 << degree_bound(rows, width)
    assert value(rows, width, solve_affine(rows), True) == optimum
    assert value(rows, width, solve_private(rows), True) == optimum
    bags, edges = decomposition(rows)
    assert value(rows, width, solve_decomposition(rows, bags, edges), True) == optimum
    _, ph_opt = oracle(rows, width, False)
    assert value(rows, width, solve_decomposition(rows, bags, edges, perfect=False), False) == ph_opt
    return not any(sum(row[j] == 2 for row in rows) == 1 for j in range(width)), len(phases)


def main():
    count = 0
    no_private = 0
    for width in range(4):
        rows = list(product((0, 1, 2), repeat=width))
        for size in range(4):
            for matrix in combinations(rows, size):
                if any(sum(row[j] == 2 for row in matrix) > 2 for j in range(width)):
                    continue
                zero_private, solutions = run(matrix)
                if zero_private:
                    assert solutions <= 1
                    no_private += 1
                count += 1
    for width in range(3, 9):
        rows = [(2,) * width, *[(1,) * i + (2,) + (0,) * (width - i - 1) for i in range(width)]]
        assert degree_bound(rows, width) == 0
        assert len(solve_affine(rows)) == width + 1
        assert not all(compatible(i, j) for i, j in combinations(rows, 2))
        assert len(list(perfect_solutions(rows))) == 1
    for q in range(2, 80):
        # All but one shared normalized pattern are interchangeable for scoring here.
        rows = [(2,) * q + (2,), (2,) * q + (0,), (1,) * (q // 2) + (0,) * (q - q // 2) + (0,)]
        witness = solve_private(rows)
        assert value(rows, q + 1, witness, True) == 3
    for j in range(4):
        a, b = divmod(j, 2)
        rows = [(2, 2, 0, 0, 2, 0), (2, 2, 0, 0, 0, 0), (a, b, 2, 2, 0, 2), (a, b, 2, 2, 0, 0)]
        run(rows)
        assert len(solve_private(rows)) == 5
    rng = Random(91742)
    for _ in range(180):
        width, height = rng.randint(1, 5), rng.randint(1, 6)
        matrix = [[rng.randrange(2) for _ in range(width)] for _ in range(height)]
        for j in range(width):
            for i in rng.sample(range(height), rng.randrange(min(height, 2) + 1)):
                matrix[i][j] = 2
        run(matrix)
    print(f"{count} exhaustive matrices ({no_private} without singly heterozygous sites)")
    print("180 seeded instances, 6 nonclique uniqueness instances, 78 large doubletons and 4 interacting doubleton cases")


if __name__ == "__main__":
    main()
