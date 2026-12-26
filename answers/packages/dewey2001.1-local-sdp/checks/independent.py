"""Compare arbitrary segment weights with recursive expansion of local paths."""
from fractions import Fraction
from itertools import product
from random import Random

from local import decode, table


def direct_families(n, m, pair, gap, starts):
    families = {}

    def extend(path, weight):
        i, j = path[-1]
        families.setdefault((i, j), {})[path] = weight
        targets = {*product(range(i + 1, n), (j + 1,)),
                   *product((i + 1,), range(j + 1, m))}
        for k, l in targets:
            if k < n and l < m:
                extend((*path, (k, l)), weight * gap(i, j, k, l) * pair[k, l])

    for start in starts:
        extend((start,), pair[start])
    return families


def branch_choice(path, endpoint_paths, minimum):
    current = path
    while current:
        endpoint = current[-1]
        cap = min(minimum, len(current))
        families = {}
        for alternative, weight in endpoint_paths[endpoint].items():
            if min(minimum, len(alternative)) == cap:
                key = ((alternative[-2], min(minimum, len(alternative) - 1))
                       if len(alternative) > 1 else None)
                families.setdefault(key, []).append(weight)
        expected = max(sum(weights) / len(weights) for weights in families.values())
        branch = ((current[-2], min(minimum, len(current) - 1))
                  if len(current) > 1 else None)
        group = families[branch]
        assert sum(group) / len(group) == expected
        current = current[:-1]


def main():
    rng = Random(81731)
    for n, m in product(range(1, 6), repeat=2):
        vertices = tuple(product(range(n), range(m)))
        pairs = {v: Fraction(rng.randrange(5), rng.randrange(1, 6)) for v in vertices}
        starts = {v for v in vertices if rng.randrange(3)}
        ends = {v for v in vertices if rng.randrange(3)}

        def gap(i, j, k, l):
            return (Fraction(1) if (k - i, l - j) == (1, 1)
                    else Fraction((2 * i + 3 * j + k + l) % 7, 1 + k + 2 * l))

        families = direct_families(n, m, pairs, gap, starts)
        for minimum in range(1, min(n, m) + 1):
            for (i, j, cap), (total, count) in table(n, m, pairs, gap, starts, minimum).items():
                weights = [w for path, w in families.get((i, j), {}).items()
                           if min(minimum, len(path)) == cap]
                assert (total, count) == (sum(weights), len(weights))
            candidates = []
            for end in ends:
                weights = [w for path, w in families.get(end, {}).items() if len(path) >= minimum]
                if weights:
                    candidates.append((sum(weights) / len(weights), end))
            result = decode(n, m, pairs, gap, starts, ends, minimum)
            if not candidates:
                assert result is None
                continue
            mean, end = min(candidates, key=lambda pair: (-pair[0], pair[1]))
            expected, path, weight = result
            assert expected == mean and path[-1] == end and len(path) >= minimum
            assert weight == families[end][path] and weight >= mean
            branch_choice(path, families, minimum)
            assert decode(n, m, pairs, gap, starts, ends, minimum, mean) is None
    print("Segment-specific enumeration matches every table cell and chosen branch average.")


if __name__ == "__main__":
    main()
