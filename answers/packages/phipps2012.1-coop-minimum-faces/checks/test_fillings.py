"""Exact checks for the packing, shelling and contour calculations."""

from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
from random import Random

import area
from boundary_dual import interval_matrix, load
from contours import shallow
from fillings import (
    Patch, boundary_distances, check_routes, coefficients, dominates, dual, generated,
    matrix, optimum,
    peel, realize, requirements,
)


def crosses(e, f):
    a, b = e
    c, d = f
    return a < c < b < d or c < a < d < b


def separator_bound(n, support):
    """Enumerate disjoint noncrossing chords, without longest-chain recursion."""
    d = [[0] * n for _ in range(n)]
    for i, j in combinations(range(n), 2):
        choices = [e for e in support if i not in e and j not in e and crosses(e, (i, j))]
        for k in range(min(j - i, n - j + i)):
            if any(len({x for e in p for x in e}) == 2 * k and
                   not any(crosses(e, f) for e, f in combinations(p, 2))
                   for p in combinations(choices, k)):
                d[i][j] = d[j][i] = k + 1
    return tuple(map(tuple, d))


def incident(e, f):
    return bool(set(e) & set(f)) or crosses(e, f)


def through_two(support):
    """Conflict graph criterion for phipps2012.2, evaluated separately."""
    events = [ev for ev in combinations(support, 2) if crosses(*ev)]
    if not events:
        return 0
    seen = {}
    linked = False
    for x in events:
        if x in seen:
            continue
        pending = [x]
        seen[x] = False
        for a in pending:
            for b in events:
                if all(incident(i, j) for i in a for j in b):
                    continue
                linked = True
                if b not in seen:
                    seen[b] = not seen[a]
                    pending.append(b)
                elif seen[a] == seen[b]:
                    return 3
    return 2 if linked else 1


def masks(n):
    chords = [e for e in combinations(range(n), 2) if e[1]-e[0] not in (1, n-1)]
    for mask in range(1 << len(chords)):
        yield {e for k, e in enumerate(chords) if (mask >> k) & 1}


def exhaust(n):
    best = {}
    for support in masks(n):
        need = requirements(n, support)
        if n <= 6:
            assert separator_bound(n, support) == need
        if need not in best:
            coefficients(need)
            best[need] = optimum(need)
            area.verify(best[need], need)
            if n <= 6:
                result = shallow(need)
                assert result.cost == best[need].cost
                assert all(u >= v for row, req in zip(boundary_distances(result.faces, n), need)
                           for u, v in zip(row, req))
        patch = best[need]
        assert min(patch.cost, 3) == through_two(support)
        paths = peel(tuple(range(n)), set(patch.faces), support)
        assert set(paths) == support
        check_routes(paths, patch)
    for k in range(max(t.cost for t in best.values()) + 1):
        for d, patch in generated(n, k).items():
            assert d == boundary_distances(patch.faces, n)
            assert patch.cost == k
            area.verify(patch, d)


def end_to_end():
    rng = Random(1789)
    for n in range(3, 8):
        for case in range(6):
            support = {e: Fraction(rng.randint(1, 9), rng.randint(1, 7))
                       for e in combinations(range(n), 2) if case == 1 or rng.randrange(6) < case}
            d = matrix(n, support)
            assert coefficients(d) == support
            g = realize(d)
            _, cuts = interval_matrix(g)
            assert all(cuts[i, j] == d[i][j] for i, j in cuts)
            if case == 1:
                assert g.bounded_faces == {3: 0, 4: 1, 5: 1, 6: 3, 7: 4}[n]
            if n <= 6 or case == 1:
                assert realize(d, contour=True).bounded_faces == g.bounded_faces
    d = matrix(8, {(0, 3): 1, (4, 7): 1})
    assert realize(d).bounded_faces == 0
    assert realize(matrix(8, {e: 1 for e in combinations(range(8), 2)})).bounded_faces == 7


def arbitrary_disks():
    """Stress the shelling on disks produced without either optimization program."""
    rng = Random(1895)
    for n in range(7, 15):
        for layers in (1, 2):
            faces = set()
            for k in range(layers):
                for i in range(n):
                    x, y = n * k + i, n * k + (i + 1) % n
                    faces.update(((x, y, y + n), (x, y + n, x + n)))
            for i in range(n):
                faces.add((layers * n + i, layers * n + (i + 1) % n, (layers + 1) * n))
            for _ in range(3 * n):
                side = {}
                for tri in faces:
                    a, b, c = tri
                    for u, v, z in ((a, b, c), (b, c, a), (c, a, b)):
                        side[u, v] = tri, z
                x, y = rng.choice(sorted(e for e in side if e[::-1] in side))
                f, a = side[x, y]
                g, b = side[y, x]
                if (a, b) not in side and (b, a) not in side:
                    faces -= {f, g}
                    faces.update(((a, x, b), (a, b, y)))
            patch = Patch(n, tuple(sorted(faces)))
            hops = boundary_distances(faces, n)
            choices = list(combinations(range(n), 2))
            rng.shuffle(choices)
            prices = {}
            for e in choices:
                if dominates(hops, requirements(n, set(prices) | {e})):
                    prices[e] = Fraction(rng.randint(1, 11), rng.randint(1, 7))
            area.verify(patch, requirements(n, set(prices)))
            paths = peel(tuple(range(n)), faces, set(prices))
            assert set(paths) == set(prices)
            check_routes(paths, patch)
            network = dual(patch, paths, prices)
            _, cuts = interval_matrix(network)
            values = matrix(n, prices)
            assert all(cuts[i, j] == values[i][j] for i, j in cuts)


def reject():
    for bad in (
            [[0]], [[0, 1], [1, 0]], [[0, 2, 1], [2, 0, 0], [1, 0, 0]],
            [[0, 1.0], [1.0, 0]], [[0, True], [True, 0]], [[0, 1], [2, 0]],
            [[0, 2, 1, 2], [2, 0, 2, 1], [1, 2, 0, 2], [2, 1, 2, 0]]):
        try:
            realize(bad)
        except ValueError:
            continue
        raise AssertionError("Invalid metric accepted")
    data = json.loads(Path(__file__).with_name("example.json").read_text())
    for key, bad in (("edges", [[0, 1, 0.1]]), ("rotations", [[-1]]),
                     ("terminals", [False, 1, 2])):
        try:
            load({**data, key: bad})
        except ValueError:
            continue
        raise AssertionError("Invalid representation accepted")


def main():
    area.cycles()
    area.collars()
    reject()
    for n in range(3, 8):
        exhaust(n)
    end_to_end()
    arbitrary_disks()
    print("Area bounds, packing, boundary matrices, route implications and exact realizations agree.")


if __name__ == "__main__":
    main()
