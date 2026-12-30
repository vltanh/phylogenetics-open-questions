"""Independent graph paths and exact tests of the attachment inverse."""
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import sys

from verify import add_edge, path_distance

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from infer_attachment import infer


def graph_data(a, b, c, p, marks, fork=0, trunk=2):
    """Use separate displayed trees, with an optional clade below a fork."""
    n = len(a)
    labels = ["r", "y"] + [("x", i) for i in range(n)] + [("z", i) for i in marks]
    matrix = [[F(0) for _ in labels] for _ in labels]
    for chosen in range(n):
        graph = {}
        add_edge(graph, "r", "v", trunk)
        if fork:
            add_edge(graph, "v", "w", fork)
        for i in range(n):
            base = "w" if fork and i else "v"
            add_edge(graph, base, ("q", i), a[i])
            add_edge(graph, ("q", i), ("x", i), b[i])
            if i in marks:
                add_edge(graph, ("q", i), ("z", i), marks[i])
        add_edge(graph, ("q", chosen), "h", 0)
        add_edge(graph, "h", "y", c)
        for i, x in enumerate(labels):
            for j, y in enumerate(labels):
                matrix[i][j] += p[chosen] * path_distance(graph, x, y)
    return dict(parents=n, witnesses=list(marks), matrix=matrix)


def validate(spec, s):
    """Check the full scaffold and recompute every measurement."""
    n = spec["parents"]
    x = tuple(range(n))
    p, h, d, b = (s[k] for k in ("probabilities", "depth", "cross", "pendant"))
    w, c = s["witnesses"], s["child"]
    assert sum(p) == 1 and min(p) > 0 and min(*h, *b, c, *w.values()) >= 0
    for i, j in product(x, repeat=2):
        assert d[i][i] == 0 and d[i][j] == d[j][i]
        assert abs(h[i] - h[j]) <= d[i][j] <= h[i] + h[j]
        for k in x:
            assert d[i][j] <= d[i][k] + d[k][j]
    m = spec["matrix"]
    assert m[0][1] == c + sum(p[i] * h[i] for i in x)
    labels = [(i, b[i]) for i in x] + [(i, w[i]) for i in spec["witnesses"]]
    for k, (i, t) in enumerate(labels, 2):
        assert m[0][k] == h[i] + t
        assert m[1][k] == c + t + sum(p[j] * d[i][j] for j in x)
        for l, (j, u) in enumerate(labels, 2):
            assert m[k][l] == (t + u + d[i][j] if k != l else 0)


def check(spec, p, unique):
    answer = infer({**spec, "probabilities": p})
    assert answer["feasible"] and answer["unique"] == unique
    validate(spec, answer["solution"])
    automatic = infer(spec)
    assert automatic["feasible"] and automatic["unique"] == unique
    validate(spec, automatic["solution"])
    if unique:
        assert answer["solution"] == automatic["solution"]
    else:
        for out in (answer, automatic):
            validate(spec, out["other"])
            assert out["other"]["probabilities"] != out["solution"]["probabilities"]


def nonstar():
    p = (F(1, 2), F(1, 3), F(1, 6))
    data = graph_data([2, 3, 1], [3, 2, 4], 2, p, {0: 1, 1: 4}, fork=3)
    example = json.loads(Path(__file__).with_name("example.json").read_text())
    assert [list(map(F, row)) for row in example["matrix"]] == data["matrix"]
    assert infer(example) == infer(data)
    check(data, p, True)
    for n in (3, 4, 5):
        p = tuple(F(2 * i + 2, n * (n + 1)) for i in range(n))
        for mask in range(2**n):
            marks = {i: F(1 + i, 2) for i in range(n) if mask >> i & 1}
            data = graph_data(range(1, n + 1), range(n, 0, -1), F(2, 3), p, marks, fork=3)
            check(data, p, n - len(marks) <= 1)


def boundary():
    n = 3
    p = (F(1, 2), F(1, 3), F(1, 6))
    for mask, choices in product(range(2**n), product(range(4), repeat=n)):
        marks = {i: F(i % 2) for i in range(n) if mask >> i & 1}
        a = tuple(v % 2 for v in choices)
        b = tuple(v // 2 for v in choices)
        data = graph_data(a, b, 0, p, marks, trunk=0)
        free = [i for i in range(n) if i not in marks or a[i] == 0]
        unique = len(free) <= 1 or all(a[i] > 0 and b[i] == 0 for i in free)
        check(data, p, unique)


def negative_cases():
    p = (F(1, 2), F(1, 2))
    data = graph_data([1, 2], [3, 4], 1, p, {})
    data["matrix"][0][1] = data["matrix"][1][0] = F(100)
    assert infer(data) == {"feasible": False}
    for broken in ({"probabilities": [0, 1]}, {"probabilities": ["1/3", "2/3"]},
                   {"witnesses": [0, 0]}, {"matrix": []}):
        data = graph_data([1, 2], [3, 4], 1, p, {0: 2})
        try:
            infer({**data, **broken})
        except ValueError:
            continue
        raise AssertionError("Accepted invalid input")
    data = graph_data([1, 2], [3, 4], 1, p, {0: 2})
    data["matrix"][1][-1] += 1
    data["matrix"][-1][1] += 1
    try:
        infer(data)
    except ValueError:
        return
    raise AssertionError("Accepted an inconsistent witness")


if __name__ == "__main__":
    nonstar()
    boundary()
    negative_cases()
    print("Weighted trees, sampling masks, zero-length stars and rejection tests passed.")
