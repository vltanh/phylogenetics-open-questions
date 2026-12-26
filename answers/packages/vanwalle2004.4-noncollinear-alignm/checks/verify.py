"""Independent affine path, packing, assignment and native record checks."""

from itertools import combinations, product
import json
from pathlib import Path
from random import Random
import subprocess
import sys
from tempfile import TemporaryDirectory

from reorder import (Block, Q, TraceGrid, assemble, candidates, maximum_assignment, pack, run,
                     waypoint_scores)


def direct_paths(dx, dy):
    """Enumerate all exact-span local traces with both ends matched."""
    if not dx or not dy:
        return

    def extend(a, b, trace):
        if a == dx and b == dy:
            if trace[-1] == "M":
                yield trace
            return
        if a < dx and b < dy:
            yield from extend(a + 1, b + 1, trace + "M")
        if a < dx and trace[-1] != "Y":
            yield from extend(a + 1, b, trace + "X")
        if b < dy and trace[-1] != "X":
            yield from extend(a, b + 1, trace + "Y")

    yield from extend(1, 1, "M")


def direct_value(trace, x, y, weights, opening, extension):
    score = 0
    previous = None
    pairs = []
    for op in trace:
        if op == "M":
            score += weights(x, y)
            pairs.append((x, y))
        else:
            score -= extension if op == previous else opening
        x += op != "Y"
        y += op != "X"
        previous = op
    return score, tuple(pairs)


def check_affine():
    rng = Random(149)
    spans = 0
    for m, n in product(range(1, 5), repeat=2):
        scores = {(i, j): Q(rng.randrange(-9, 10), 2) for i in range(m) for j in range(n)}
        for opening, extension in ((Q(1), Q(1, 2)), (Q(0), Q(0)), (Q(5), Q(1))):
            direct = {}
            for i, j in product(range(m), range(n)):
                for a, b in product(range(i, m), range(j, n)):
                    choices = [direct_value(op, i, j, lambda x, y: scores[x, y], opening, extension)
                               for op in direct_paths(a - i + 1, b - j + 1)]
                    best = max((value for value, _ in choices), default=0)
                    if best > 0:
                        direct[(i, a + 1), (j, b + 1)] = best
            weights = lambda i, j: scores[i, j]
            generated = list(candidates(weights, m, n, opening, extension, max(m, n)))
            assert {(hit.x, hit.y): hit.value for hit in generated} == direct
            for hit in generated:
                assert (hit.value, hit.pairs) == direct_value(hit.operations, hit.x[0], hit.y[0],
                                                             weights, opening, extension)
                spans += 1
            best = TraceGrid(weights, (0, m), (0, n), opening, extension).best()
            assert (best.value if best else 0) == max(direct.values(), default=0)
    return spans


def check_assignment():
    rng = Random(111)

    def oracle(values, row, used):
        if row == len(values):
            return Q(0)
        options = [oracle(values, row + 1, used)]
        for j, w in enumerate(values[row]):
            if j not in used:
                options.append(w + oracle(values, row + 1, used | {j}))
        return max(options)

    checked = 0
    for n, m in product(range(5), repeat=2):
        for _ in range(7):
            values = [[Q(rng.randrange(-8, 11), rng.randrange(1, 6)) for _ in range(m)] for _ in range(n)]
            found = maximum_assignment(values)
            assert len({i for i, _ in found}) == len({j for _, j in found}) == len(found)
            assert sum(values[i][j] for i, j in found) == oracle(values, 0, set())
            checked += 1
    return checked


def check_packing():
    rng = Random(713)

    def disjoint(hits, field):
        occupied = set()
        for hit in hits:
            span = set(range(*getattr(hit, field)))
            if occupied & span:
                return False
            occupied.update(span)
        return True

    long = Block((0, 2), (0, 2), Q(7), (), "")
    short_left = Block((0, 1), (1, 2), Q(5), (), "")
    short_right = Block((1, 2), (0, 1), Q(5), (), "")
    greedy = pack((long, short_left, short_right), 0)
    assert (greedy.lower, greedy.upper) == (7, 10)
    exact = pack((long, short_left, short_right))
    assert (exact.lower, exact.upper) == (10, 10)

    checked = 0
    for _ in range(96):
        hits = []
        for _ in range(rng.randrange(1, 10)):
            a, b = rng.randrange(8), rng.randrange(8)
            x, y = (a, a + rng.randrange(1, 5)), (b, b + rng.randrange(1, 5))
            hits.append(Block(x, y, Q(rng.randrange(1, 11), rng.randrange(1, 5)), (), ""))
        reference = Q(0)
        for k in range(len(hits) + 1):
            for chosen in combinations(hits, k):
                if disjoint(chosen, "x") and disjoint(chosen, "y"):
                    reference = max(reference, sum(b.value for b in chosen))
        left, right = Q(0), sum(b.value for b in hits)
        for limit in (0, 1, 3, 10, None):
            result = pack(hits, limit)
            assert disjoint(result.blocks, "x") and disjoint(result.blocks, "y")
            assert left <= result.lower <= reference <= result.upper <= right
            left, right = result.lower, result.upper
            checked += 1
        assert left == right == reference
    return checked


def supported(native):
    lines = iter(native.splitlines())
    assert next(lines) == "ALIGNM"
    result = {}
    for line in lines:
        names = line[1:].split()
        assert line.startswith(">")
        if len(names) == 1:
            continue
        assert len(names) == 2
        x, y, score = (tuple(map(int, next(lines).split())) for _ in range(3))
        assert len(x) == len(y) == len(score) and score == (1,) * len(x)
        result[tuple(names)] = set(zip(x, y))
    return result


def check_interface():
    path = Path(__file__).with_name("swapped.json")
    spec = json.loads(path.read_text())
    native, summary = run(spec, None, None)
    complete = {(i, (i + 3) % 8 + 1) for i in range(1, 9)}
    assert supported(native)["p", "q"] == complete
    assert summary["assembly"] == {"residue_unique": True, "collinear": False, "aligned_columns": 8}
    assert {pair["lower"] for pair in summary["pairs"]} == {"24"}
    assert summary["joint_score"] == {"lower": "72", "upper": "72", "optimal": True}
    unknown = {key: value for key, value in spec.items() if key != "domains"}
    unknown.update(max_span=4, min_span=2, min_score=6)
    unsegmented, fitted = run(unknown, None, None)
    assert supported(unsegmented) == supported(native)
    assert fitted["joint_score"] == summary["joint_score"]
    matrix = {(a, b): Q(3 if a == b else -5) for a, b in product("AW", repeat=2)}
    best_monotone = TraceGrid(lambda i, j: matrix[spec["sequences"]["p"][i], spec["sequences"]["q"][j]],
                             (0, 8), (0, 8), 6, 2).best()
    assert len(best_monotone.pairs) == 4 and best_monotone.value == 12
    with TemporaryDirectory() as folder:
        artifact = Path(folder) / "blocks.alignm"
        app = Path(__file__).with_name("reorder.py")
        completed = subprocess.run([sys.executable, str(app), str(path), "--output", str(artifact)],
                                   check=True, capture_output=True, text=True)
        assert artifact.read_text() == native and json.loads(completed.stdout) == summary

    adversarial = {"sequences": {"u": "A", "v": "W"}, "match": 2, "mismatch": -9,
                   "domains": {"u": [[1, 1]], "v": [[1, 1]]},
                   "waypoints": [{"positions": {"u": 1, "v": 1}, "score": "5/2"}]}
    _, fitted = run(adversarial, None, None)
    assert fitted["pairs"][0]["blocks"][0]["score"] == "2"
    guides = waypoint_scores([{"positions": {"u": 1, "v": 1}, "score": 0},
                              {"positions": {"u": 1, "v": 1}, "score": 1},
                              {"positions": {"u": 1, "v": 1}, "score": Q(1, 2)}],
                             ("u", "v"), adversarial["sequences"], Q(4))
    assert guides["u", "v"][0, 0] == 2

    record = lambda i, j: (Block((i, i + 1), (j, j + 1), Q(1), ((i, j),), "M"),)
    conflicting = (("p", "q", record(0, 0)), ("q", "r", record(0, 0)), ("p", "r", record(1, 0)))
    assert assemble({"p": "AA", "q": "A", "r": "A"}, conflicting)["residue_unique"] is False
    assert assemble({"p": "AA", "q": "A"}, (("p", "q", record(1, 0)),))["collinear"] is True


if __name__ == "__main__":
    print(f"Verified {check_affine()} exact affine spans against trace enumeration")
    print(f"Verified {check_assignment()} weighted partial assignments and {check_packing()} packing bounds")
    check_interface()
    print("Verified swapped domains, guide replacement, residue uniqueness and ALIGNM export")
