"""Compare the row search with exhaustive phase and deletion enumeration."""

from itertools import combinations, combinations_with_replacement, product
from random import Random

from repair import repair, resolve, support, pivot, network
from signed import delete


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
    if not matrix:
        return True
    return any(all(len((a & b)-{z}) <= 1 for a, b in combinations(set(map(support, matrix)), 2))
               for z in range(len(matrix[0])))


def circuit(n):
    return ["2" + "".join("2" if j in (i, (i+1) % n) else "0" for j in range(n))
            for i in range(n)]


def graph_checks(rng):
    for _ in range(320):
        size = rng.randrange(3, 10)
        nodes = set(range(size))
        allowed = {i for i in nodes if rng.random() < .7}
        edges = [(i, j, rng.randrange(2)) for i, j in combinations(nodes, 2)
                 if rng.random() < .55]

        def possible(removed):
            return any(all(i in removed or j in removed or color[i] ^ color[j] == sign
                           for i, j, sign in edges) for color in product(range(2), repeat=size))

        k = rng.randrange(3)
        got = delete(edges, allowed, k)
        assert (got is not None) == any(possible(c) for c in
                                        combinations(allowed, min(len(allowed), k)))
        if got is not None:
            assert len(got) <= k and got <= allowed and possible(got)


def residual(rows, k, z):
    width = len(rows[0])
    ids = set(range(len(rows)))
    masks = list(map(support, rows))
    if any(resolve(rows, c, width) is None for c in combinations(ids, min(len(rows), 4))):
        return
    petals = [h-{z} for h in masks if z in h]
    if not petals or set.intersection(*map(set, petals)):
        return
    edges = list(network(rows, masks, ids, z, width))
    for r in range(k+1):
        for gone in combinations(ids, r):
            rest = ids-set(gone)
            left = [h-{z} for i, h in enumerate(masks) if i in rest and z in h]
            works = resolve(rows, rest, width) is not None
            graph = delete([e for e in edges if not set(e[:2]) & set(gone)], set(), 0)
            assert graph is None or works
            if left and not set.intersection(*map(set, left)):
                assert (graph is not None) == works, (rows, gone, edges)


def main():
    for width, size, ancestors in [(2, 4, [None, "00", "01", "10", "11"]), (3, 3, [None, "000"])]:
        pool = ["".join(word) for word in product("012", repeat=width)]
        for n in range(size + 1):
            for matrix in combinations_with_replacement(pool, n):
                if in_class(matrix):
                    for ancestor in ancestors:
                        for budget in range(min(n, 1) + 1):
                            check(matrix, budget, ancestor)

    sharp = ["222", "100", "010", "001"]
    for ancestor in [None, "000"]:
        for n in range(5):
            for rows in combinations(sharp, n):
                assert (repair(rows, 0, ancestor) is None) == (n == 4)
                check(rows, 1, ancestor)

    rng = Random(112358)
    supports = [(), (0,), (1,), (2,), (3,), (4,), (0, 1, 2), (2, 3, 4)]
    for _ in range(400):
        matrix = []
        for _ in range(rng.randrange(1, 7)):
            mask = rng.choice(supports)
            matrix.append("".join("2" if i in mask else rng.choice("01") for i in range(5)))
        ancestor = rng.choice([None, "".join(rng.choices("01", k=5))])
        check(matrix, rng.randrange(3), ancestor)

    graph_checks(rng)
    for n in (5, 6, 7):
        rows = circuit(n)
        residual(rows, 2, 0)
        assert (repair(rows, 0) is None) == (n % 2 == 1)
        assert repair(rows, 1) is not None
        assert (repair(rows+rows, 1) is None) == (n % 2 == 1)
        assert repair(rows+rows, 2) is not None
    for _ in range(160):
        rows = rng.sample(circuit(5), rng.randint(3, 5))
        for _ in range(rng.randint(1, 3)):
            ext = list(rng.choice("01")+"00000")
            for x in rng.sample(range(1, 6), rng.randint(1, 2)):
                ext[x] = rng.choice("12")
            row = "".join(ext)
            if in_class(rows+[row]) and pivot(list(map(support, rows+[row])), 6) == 0:
                rows.append(row)
        residual(rows, 2, 0)
        width = len(rows[0])
        for k in (0, 1, 2):
            got = repair(rows, k)
            expected = any(resolve(rows, set(range(len(rows)))-set(gone), width) is not None
                           for gone in combinations(range(len(rows)), k))
            assert (got is not None) == expected
            if got is not None:
                assert fits([h for pair in got[1].values() for h in pair])
    for rows in [["22200", "22020", "22002", "00010", "01100"],
                 ["22200", "22020", "20002", "11000", "00010"],
                 ["2220", "0222"]]:
        for root in (None, "0"*len(rows[0])):
            check(rows, 1, root)
    for _ in range(90):
        n = rng.randint(4, 7)
        petals = [{i, i % n+1} for i in range(1, n+1)]
        parts = rng.sample(petals, rng.randint(3, n))
        for petal in parts:
            if rng.random() < .5:
                n += 1
                petal.add(n)
        rows = ["2"+"".join("2" if i in p else "0" for i in range(1, n+1)) for p in parts]
        for _ in range(rng.randint(0, 5)):
            row = rng.choice("01")+"".join(rng.choices("012", [8, 2, 1], k=n))
            if all(len(support(row) & support(r)) <= 1 for r in rows):
                rows.append(row)
        residual(rows, 2, 0)
        for k in (0, 1, 2):
            expected = any(resolve(rows, set(range(len(rows)))-set(gone), n+1) is not None
                           for gone in combinations(range(len(rows)), k))
            assert expected == (repair(rows, k) is not None)
    try:
        repair(["22220", "02222"], 0)
    except ValueError:
        pass
    else:
        raise AssertionError("supports without a pivot must be rejected")
    print("Phase enumeration, signed cuts and residual checks passed.")


if __name__ == "__main__":
    main()
