"""Exhaustive signed five-taxon competitors and exact-integer path examples."""
from itertools import combinations, product


def complete(base, insertions):
    table = [[0, base], [base, 0]]
    for a, b, left, right in insertions:
        row = []
        for i in range(len(table)):
            if i == a:
                value = left
            elif i == b:
                value = right
            else:
                value = max(left + table[b][i], right + table[a][i]) - table[a][b]
            row.append(value)
        for i, value in enumerate(row):
            table[i].append(value)
        table.append([*row, 0])
    return table


def four_point(table):
    for i, j, k, l in combinations(range(len(table)), 4):
        sums = sorted([table[i][j] + table[k][l], table[i][k] + table[j][l],
                       table[i][l] + table[j][k]])
        if sums[1] != sums[2]:
            return False
    return True


def main():
    pairs = list(combinations(range(5), 2))
    competitors = 0
    checks = 0
    strict = 0
    # The first triangle is 012; at every subsequent insertion, try every current edge.
    schemes = []
    for a, b in combinations(range(3), 2):
        for c, e in [*combinations(range(3), 2), (a, 3), (b, 3)]:
            schemes.append([(0, 1), (a, b), (c, e)])
    for values in product([-1, 0, 1], repeat=len(pairs)):
        table = [[0] * 5 for _ in range(5)]
        for (i, j), value in zip(pairs, values):
            table[i][j] = table[j][i] = value
        if not four_point(table):
            continue
        competitors += 1
        for scheme in schemes:
            insertions = [(a, b, table[z][a], table[z][b])
                          for z, (a, b) in enumerate(scheme, start=2)]
            fit = complete(table[0][1], insertions)
            assert four_point(fit)
            assert all(table[i][j] <= fit[i][j] for i, j in pairs)
            assert all(fit[z][a] == x and fit[z][b] == y
                       for z, (a, b, x, y) in enumerate(insertions, start=2))
            checks += 1
            strict += table != fit
    for n in range(3, 65):
        fit = complete(1, [(z-1, z-2, 1, 2) for z in range(2, n)])
        assert fit[0][-1] - 2 == n-3
    print(f"{competitors} signed tree functions; {checks} completions; "
          f"{strict} strict dominations. Path overshoots verified through 64 labels.")


if __name__ == "__main__":
    main()
