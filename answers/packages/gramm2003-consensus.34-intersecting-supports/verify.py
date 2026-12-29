"""Compare the row search with exhaustive phase and deletion enumeration."""

from itertools import combinations, combinations_with_replacement, product
from random import Random

from repair import repair


def phases(row):
    choices = [("0", "1") if allele == "2" else (allele,) for allele in row]
    for a in product(*choices):
        b = tuple(("1" if bit == "0" else "0") if allele == "2" else bit
                  for bit, allele in zip(a, row))
        if a <= b:
            yield "".join(a), "".join(b)


def fits(haps):
    if not haps:
        return True
    return all(len({(h[i], h[j]) for h in haps}) < 4
               for i, j in combinations(range(len(haps[0])), 2))


def brute(matrix, k, ancestor):
    # Deletion feasibility is hereditary, so testing exactly min(k,n) is enough.
    for keep in combinations(matrix, max(0, len(matrix) - k)):
        for resolution in product(*(phases(row) for row in keep)):
            haps = [h for pair in resolution for h in pair]
            if fits(haps + ([] if ancestor is None else [ancestor])):
                return True
    return False


def check(matrix, k, ancestor):
    result = repair(matrix, k, ancestor)
    assert (result is not None) == brute(matrix, k, ancestor), (matrix, k, ancestor, result)
    if result is not None:
        deleted, haps = result
        assert len(deleted) == len(set(deleted)) <= k
        assert set(haps) == set(range(len(matrix))) - set(deleted)
        for i, (a, b) in haps.items():
            assert "".join(x if x == y else "2" for x, y in zip(a, b)) == matrix[i]
        observed = [h for pair in haps.values() for h in pair]
        assert fits(observed + ([] if ancestor is None else [ancestor]))


def in_class(matrix):
    sets = {frozenset(i for i, a in enumerate(row) if a == "2") for row in matrix}
    return all(len(a & b) <= 1 for a, b in combinations(sets, 2))


def main():
    count = 0
    for width, size, ancestors in [(2, 4, [None, "00", "01", "10", "11"]), (3, 3, [None, "000"])]:
        pool = ["".join(word) for word in product("012", repeat=width)]
        for n in range(size + 1):
            for matrix in combinations_with_replacement(pool, n):
                if in_class(matrix):
                    for ancestor in ancestors:
                        for budget in range(min(n, 1) + 1):
                            check(matrix, budget, ancestor)
                            count += 1
    sharp = ["222", "100", "010", "001"]
    for ancestor in [None, "000"]:
        for n in range(5):
            for rows in combinations(sharp, n):
                assert (repair(rows, 0, ancestor) is None) == (n == 4)
                check(rows, 1, ancestor)
                count += 1
    rng = Random(112358)
    # Two supports of size three share exactly their middle site. Generate both
    # phases, repeated support types, fully observed background and arbitrary roots.
    supports = [(), (0,), (1,), (2,), (3,), (4,), (0, 1, 2), (2, 3, 4)]
    for _ in range(400):
        matrix = []
        for _ in range(rng.randrange(1, 7)):
            mask = rng.choice(supports)
            matrix.append("".join("2" if i in mask else rng.choice("01") for i in range(5)))
        ancestor = rng.choice([None, "".join(rng.choices("01", k=5))])
        check(matrix, rng.randrange(3), ancestor)
        count += 1
    try:
        repair(["2220", "0222"], 0)
    except ValueError:
        pass
    else:
        raise AssertionError("overlapping supports should be rejected")
    print(f"{count} matrix/budget/ancestor comparisons passed")


if __name__ == "__main__":
    main()
