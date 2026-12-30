"""Independent controls for split reduction, compressed placements and optimality."""

from copy import deepcopy
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path
from random import Random
import unittest

from decision import coefficients, kernel, matrix, minimum, pieces
from ports import Ports, assign, partitions_direct, profile_word, representatives, segments, shrink
from routing import cut_tests, feasible, price_search, tight
from events import components, hub_paths, bounds
from verify import D, candidate_topologies, distances
from verify_network import verify


def nontrivial(n):
    return tuple((i, j) for i, j in combinations(range(n), 2) if 1 < j - i < n - 1)


def crossing(e, f):
    a, b = e
    x, y = f
    return len({a, b, x, y}) == 4 and (a < x < b) != (a < y < b)


def one_face(support):
    """Phipps and Bereg's incident clique criterion."""
    live = [e for e in support if any(crossing(e, f) for f in support)]
    if any(set(e).isdisjoint(f) and not crossing(e, f)
           for e, f in combinations(live, 2)):
        return None
    return int(bool(live))


def example(name):
    return json.loads((Path(__file__).parent / "examples" / name).read_text())


def sketch(word, runs):
    out = []
    pos = 0
    for length in runs:
        stop = pos + length - 1
        out.append(profile_word(word[pos:stop]))
        if stop != len(word):
            out.append(word[stop])
        pos += length
    return tuple(out)


class Decisions(unittest.TestCase):
    def test_small_supports(self):
        for n in range(4, 7):
            pairs = nontrivial(n)
            for mask in range(1 << len(pairs)):
                s = {p: i + 1 for i, p in enumerate(pairs) if mask >> i & 1}
                d = matrix(n, s)
                self.assertEqual(coefficients(d), s)
                small = one_face(s)
                self.assertEqual(minimum(d, 1), small)
                self.assertEqual(minimum(d, 1, direct=True), small)
                if small is None:
                    self.assertEqual(minimum(d, 2), minimum(d, 2, direct=True))

    def test_hub_routes(self):
        for n in range(4, 8):
            chords = nontrivial(n)
            for mask in range(1 << len(chords)):
                support = [e for i, e in enumerate(chords) if mask >> i & 1]
                for part in components(support):
                    paths = hub_paths(n, part)
                    if paths is None:
                        continue
                    for lo, hi in combinations(range(n), 2):
                        self.assertTrue(any(all(
                            tight(path, choice, int(lo <= a < hi), int(lo <= b < hi))
                            for (a, b), path in paths.items()) for choice in range(4)))

    def test_event_bounds(self):
        grid = {(0, 5): 1, (1, 4): 1, (2, 7): 1, (3, 6): 1}
        self.assertEqual(bounds(grid), (4, 4))
        self.assertEqual(minimum(matrix(8, grid), 4), 4)
        blocks = {(4 * i + j, 4 * i + j + 2): 1 for i in range(3) for j in range(2)}
        self.assertEqual(bounds(blocks), (3, 3))
        self.assertEqual(minimum(matrix(12, blocks), 3), 3)

    def test_weighted_controls(self):
        rng = Random(412)
        for n in range(4, 9):
            for _ in range(8):
                _, graph = rng.choice(list(candidate_topologies(n)))
                d = distances([(u, v, rng.randint(1, 8)) for u, v in graph], range(n))
                self.assertIsNotNone(minimum(d, 2))
                s = {p: 1 for p in nontrivial(n) if rng.randrange(4) == 0}
                d = matrix(n, s)
                self.assertEqual(minimum(d, 2), minimum(d, 2, direct=True))

    def test_prices_against_paths(self):
        for f, edges in ((1, ((0, 1),)), (2, ((0, 1), (0, 2), (1, 2)))):
            for bases in product(range(f), repeat=4):
                tests = cut_tests(f, ((0, 2), (1, 3)), bases)
                self.assertEqual(feasible(f, edges, tests), price_search(f, edges, tests))
        tests = cut_tests(2, ((0, 2), (1, 3), (2, 4)), (2, 1, 0, 3, 1))
        edges = ((0, 2), (0, 1), (1, 3))
        self.assertEqual(feasible(2, edges, tests), price_search(2, edges, tests))

    def test_schedule_language(self):
        for word in product((1, 2, 3), repeat=5):
            for count in (1, 2, 3, 4):
                direct = set()
                for cuts in combinations(range(1, len(word) + 1), count - 1):
                    endpoints = (0,) + cuts + (len(word) + 1,)
                    lengths = tuple(v - u for u, v in zip(endpoints, endpoints[1:]))
                    direct.add(sketch(word, lengths))
                compressed = [sketch(word, sizes) for sizes in segments(word, count)]
                self.assertEqual(set(compressed), direct)
                self.assertEqual(len(compressed), len(direct))

    def test_long_ladders(self):
        n = 18
        support = tuple((i, i + n // 2) for i in range(n // 2))
        p = Ports(n, support)
        self.assertEqual(p.faults, 0)
        roles = ((0, False), (2, True), (1, False), (3, True))
        flags = tuple(flag for _, flag in roles)
        expanded = list(partitions_direct(n, flags))
        compressed = list(p.placements(flags))
        self.assertLess(len(compressed), len(expanded))

        def signatures(layouts):
            return {cut_tests(2, support, assign(row, roles)) for row in layouts}
        self.assertEqual(signatures(expanded), signatures(compressed))
        self.assertEqual(minimum(matrix(n, dict.fromkeys(support, 1)), 1), 1)

    def test_copy_colors(self):
        # Along a pair of equally ordered blocks, all interval constraints for the
        # copies follow from a choice of one left and one right endpoint.
        for k in range(1, 7):
            for lo, hi in combinations(range(2*k), 2):
                left = [int(lo <= i < hi) for i in range(k)]
                right = [int(lo <= i+k < hi) for i in range(k)]
                def ok(i, j):
                    for inner in product(range(2), repeat=4):
                        def eq(a, b):
                            bits = (a,) + inner + (b,)
                            return sum(x != y for x, y in zip(bits, bits[1:])) == (a != b)
                        if eq(left[i], right[j]) and not all(map(eq, left, right)):
                            return False
                    return True
                self.assertTrue(any(ok(i, j) for i in range(k) for j in range(k)))

    def test_ladder_shapes(self):
        for word in product((1, 2, 3), repeat=7):
            pairs = [(0, 8)]
            for m in word:
                x, y = pairs[-1]
                pairs.append((x + (m & 1), y + (m >> 1)))
            pairs = tuple(pairs)
            chosen = representatives(pairs)
            self.assertLessEqual(len(chosen), 6)
            self.assertEqual(chosen[0], pairs[0])
            self.assertEqual(chosen[-1], pairs[-1])
            self.assertTrue(set(chosen) <= set(pairs))
            if len(chosen) == 3:
                u, v = chosen[1]
                self.assertTrue(pairs[0][0] < u < pairs[-1][0] or
                                pairs[0][0] == pairs[-1][0])
                self.assertTrue(pairs[0][1] < v < pairs[-1][1] or
                                pairs[0][1] == pairs[-1][1])

    def test_kernel(self):
        for n, s in (
                (12, tuple((i, i + 6) for i in range(6))),
                (9, tuple((0, i) for i in range(2, 8)) + ((1, 8),)),
                (12, ((0, 6), (0, 7), (0, 8), (1, 8), (2, 8), (3, 8),
                      (4, 9), (4, 10), (5, 11)))):
            d = matrix(n, dict.fromkeys(s, 1))
            ((size, chosen),) = kernel(d, 1)
            self.assertLess(size, n)
            self.assertEqual(minimum(d, 1, direct=True), 1)
            self.assertEqual(minimum(matrix(size, dict.fromkeys(chosen, 1)), 1, direct=True), 1)
            self.assertIsNone(kernel(d, 0))
        rng = Random(12047)
        reduced = 0
        for n in range(8, 12):
            for _ in range(40):
                p = {x: 1 for x in nontrivial(n) if rng.randrange(5) == 0}
                d = matrix(n, p)
                self.assertEqual(minimum(d, 2), minimum(d, 2, direct=True))
                for k, support in pieces(d):
                    size, cols = shrink(Ports(k, support))
                    if len(cols) < len(support):
                        reduced += 1
                        self.assertEqual(
                            minimum(matrix(k, dict.fromkeys(support, 1)), 2, direct=True),
                            minimum(matrix(size, dict.fromkeys(cols, 1)), 2, direct=True))
        self.assertGreater(reduced, 0)
        d = matrix(600, {(i, i + 300): i + 1 for i in range(300)})
        self.assertEqual(kernel(d, 1), ((6, ((0, 3), (1, 4), (2, 5))),))
        with self.assertRaises(ValueError):
            kernel(d, True)

    def test_gluing(self):
        # Each diagonal pair requires a face. The labelled corner belongs to both cycles.
        d = matrix(7, {(0, 2): 1, (1, 3): 2, (3, 5): 3, (4, 6): 4})
        self.assertEqual(minimum(d, 2), 2)
        repeated = (0, 1, 2, 3, 0, 4, 5, 6)
        blown = tuple(tuple(d[i][j] for j in repeated) for i in repeated)
        self.assertEqual(minimum(blown, 2), 2)

    def test_nonplanar_surgery(self):
        bad = example("three_faces.json")
        bad["rotation"][1].reverse()
        with self.assertRaises(ValueError):
            verify(bad)
        bad = example("three_faces.json")
        bad["edges"][0][2] += 1
        with self.assertRaises(ValueError):
            verify(bad)
        bad = example("three_faces.json")
        bad["leaves"][:2] = reversed(bad["leaves"][:2])
        with self.assertRaises(ValueError):
            verify(bad)

    def test_examples(self):
        first = example("three_faces.json")
        second = example("four_faces.json")
        self.assertEqual(verify(first), {"faces": 3, "minimum": 3, "optimal": True})
        self.assertEqual(verify(second), {"faces": 4, "minimum": 3, "optimal": False})
        with self.assertRaises(ValueError):
            verify(first, strict=True)
        strict = deepcopy(first)
        for e in strict["edges"][-9:]:
            e[2] = "1/6"
        for i in range(9):
            for j in range(9):
                if i != j:
                    strict["matrix"][i][j] = str(D[i][j] + Fraction(1, 3))
        self.assertTrue(verify(strict, strict=True)["optimal"])
        shifted = {((a + 1) % 9, (b + 1) % 9): w for (a, b), w in coefficients(D).items()}
        weighted = {tuple(sorted(k)): Fraction(i + 1, 7) for i, k in enumerate(shifted)}
        self.assertEqual(minimum(matrix(9, weighted), 3), 3)


if __name__ == "__main__":
    unittest.main()
