"""Compare affine and tag tests with exact enumeration on synthetic matrices."""

from itertools import combinations, combinations_with_replacement, product
from random import Random

from encoding import (decode_explanation, lift_explanation, perfect_phases,
                      phase_masks, tag_encoding)


def pairs(row):
    hetero = [i for i, entry in enumerate(row) if entry == "2"]
    fixed = sum(1 << c for c, entry in enumerate(row) if entry == "1")
    mask = sum(1 << c for c in hetero)
    return [(h, h ^ mask) for values in product((0, 1), repeat=max(0, len(hetero) - 1))
            for h in [fixed + sum(v << c for v, c in zip(values, hetero[1:]))]]


def four_gamete_free(haplotypes, width):
    return all(len({((h >> i) & 1, (h >> j) & 1) for h in haplotypes}) < 4
               for i, j in combinations(range(width), 2))


def union(selection):
    return set().union(*selection)


def optimum(rows, perfect):
    width = len(rows[0]) if rows else 0
    explanations = (union(p) for p in product(*map(pairs, rows)))
    return min((len(h) for h in explanations
                if not perfect or four_gamete_free(h, width)), default=None)


def check_matrix(rows):
    width = len(rows[0]) if rows else 0
    positions, count = phase_masks(rows)
    affine = perfect_phases(rows, positions, count)
    exact_feasible = []
    for selection in product(*map(pairs, rows)):
        signature = sum(mask for relative, (h, _) in zip(positions, selection)
                        for col, mask in relative.items() if (h >> col) & 1)
        admissible = four_gamete_free(union(selection), width)
        assert admissible == (affine is not None and affine.contains(signature)), rows
        if admissible:
            exact_feasible.append(selection)
    result = tag_encoding(rows)
    assert bool(exact_feasible) == (result.status != "infeasible"), rows
    if width and exact_feasible and all(sum(row[c] == "2" for row in rows) <= 1
                                       for c in range(width)):
        assert result.status == "encoded", rows
    if result.status == "encoded":
        assert [r.count("2") for r in result.target] == [r.count("2") for r in rows]
        if rows:
            observed = tuple(c.count("2") for c in zip(*result.target))
            expected = tuple(c.count("2") for c in zip(*rows)) + (0,) * len(result.tags[0])
            assert observed == expected, rows
        else:
            assert not result.target
        target_pairs = list(map(pairs, result.target))
        for selection in exact_feasible:
            lifted = lift_explanation(width, result, selection)
            assert len(lifted) == len(union(selection)), rows
            assert all(any({a, b} <= lifted for a, b in choices) for choices in target_pairs), rows
        assert optimum(result.target, False) == optimum(rows, True), rows
        for selection in product(*map(pairs, result.target)):
            decoded = decode_explanation(rows, result, selection)
            assert len(decoded) <= len(union(selection)), rows
            assert all(any({a, b} <= decoded for a, b in pairs(row)) for row in rows), rows
            assert four_gamete_free(decoded, width), rows
        for i in range(len(rows)):
            for a, b in pairs(rows[i]):
                assert result.allowed[i].contains(a) == any(
                    s[i] == (a, b) for s in exact_feasible
                ), rows
    return result.status


def check_boolean_classifier():
    count = 0
    for m in range(4):
        size = 1 << m
        permitted = {tuple([0] * size), tuple([1] * size)}
        for i in range(m):
            permitted.add(tuple((x >> i) & 1 for x in range(size)))
            permitted.add(tuple(1 - ((x >> i) & 1) for x in range(size)))
        for f in product((0, 1), repeat=size):
            phase_faithful = all(
                f[x] + f[x ^ (1 << i) ^ (1 << j)] == f[x ^ (1 << i)] + f[x ^ (1 << j)]
                for i, j in combinations(range(m), 2) for x in range(size)
            )
            assert phase_faithful == (f in permitted)
            count += 1
    return count


def main():
    example = ("22200", "11200", "01010", "10101")
    flexible = ("2220000", "1120000", "0101000", "1010100", "0101022", "0101010")
    assert check_matrix(()) == "encoded"
    assert check_matrix(("220", "222")) == "coupled"
    assert check_matrix(("000", "012", "022")) == "shared forbidden endpoint"
    assert check_matrix(("00", "01", "10", "11")) == "infeasible"
    assert check_matrix(("222", "000", "011", "101")) == "infeasible"
    assert check_matrix(example) == "encoded"
    assert optimum(example, False) == 5 and optimum(example, True) == 6
    assert check_matrix(flexible) == "encoded"
    assert len(set(tag_encoding(flexible).tags)) < len(flexible)
    assert optimum(flexible, False) == 7 and optimum(flexible, True) == 8
    matrices = 0
    rejections = set()
    for width, num_rows in ((2, 4), (3, 3)):
        all_rows = ["".join(tokens) for tokens in product("012", repeat=width)]
        for rows in combinations_with_replacement(all_rows, num_rows):
            rejections.add(check_matrix(rows))
            matrices += 1
    random = Random(14582)
    for _ in range(1000):
        rows = tuple("".join(random.choices("012", k=4)) for _ in range(5))
        rejections.add(check_matrix(rows))
        matrices += 1
    assert "shared forbidden endpoint" in rejections
    print(f"Checked {matrices} matrices, including all tagged phase decodings and {check_boolean_classifier()} Boolean functions.")


if __name__ == "__main__":
    main()
