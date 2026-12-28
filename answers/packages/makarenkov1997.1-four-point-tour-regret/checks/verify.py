"""Check every Yushmanov traversal and Hamiltonian optimum on small full tables."""
from itertools import combinations, permutations, product


def tour(d, r, order):
    cycle = (r, *order, r)
    return sum(d[a][b] for a, b in zip(cycle, cycle[1:]))


def yushmanov(d, r, order):
    for i, (a, b) in enumerate(zip(order, order[1:])):
        chosen = d[a][b] - d[r][b]
        if any(chosen > d[a][c] - d[r][c] for c in order[i+2:]):
            return False
    return True


def slack(d, r, others):
    gaps = []
    for a, b, c in combinations(others, 3):
        sums = sorted((d[r][a]+d[b][c], d[r][b]+d[a][c], d[r][c]+d[a][b]))
        gaps.append(sums[2] - sums[1])
    return max(gaps, default=0)


def check(n, alphabet):
    edges = list(combinations(range(n), 2))
    matrices = runs = 0
    for vals in product(alphabet, repeat=len(edges)):
        d = [[0] * n for _ in range(n)]
        for (a, b), value in zip(edges, vals):
            d[a][b] = d[b][a] = value
        matrices += 1
        for r in range(n):
            rest = [i for i in range(n) if i != r]
            candidates = list(permutations(rest))
            optimum = min(tour(d, r, p) for p in candidates)
            errors = [tour(d, r, p) - optimum for p in candidates if yushmanov(d, r, p)]
            runs += len(errors)
            defect = slack(d, r, rest)
            assert max(errors) <= (n-3)*defect
            if n == 4:
                assert max(errors) == defect
    return matrices, runs


if __name__ == "__main__":
    for n, values in [(4, [-1, 0, 1]), (5, [1, 2])]:
        matrices, runs = check(n, values)
        print(f"{n} taxa: {matrices} matrices, {runs} admissible rooted runs")
