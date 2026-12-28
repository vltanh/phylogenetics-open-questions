"""Independent forward evaluation and edge checks for the forest solver."""
from copy import deepcopy
import json
from pathlib import Path
import random

import sympy as sp
from z3.z3num import Numeral

from forest import parse, solve
from recover import solve as local_solve


def forward(q):
    g, x, h, k = q
    a = g**2*h+2*g*(1-g)+(1-g)**2*k*x
    b = g**2*h+g*(1-g)*(3-x)+(1-g)**2*k
    c = g+(1-g)*x
    d = 1-g+g*x
    e = g**2*h*x+2*g*(1-g)+(1-g)**2*k
    return (a/(b*c), e/(b*d), x/(c*d)), dict(A=b, B=c, C=d)


def check(data):
    shape, edges = parse(data)
    result = solve(data)
    assert result is not None
    radii, qs, lengths = result
    gains = []
    for target, q, r in zip(shape, qs, radii):
        g, x, h, k = q
        assert 0 < g < 1 and 0 < x < 1 and 0 < h <= 1 and 0 < k <= 1
        s, scores = forward(q)
        assert s == tuple(Numeral(str(z)) for z in target)
        assert r == 1/scores["C"]-1
        gains.append(scores)
    for prob, (weight, ends) in zip(lengths, edges):
        assert 0 < prob < 1
        value = prob
        for i, port in ends:
            value *= gains[i][port]
        assert value == Numeral(str(weight))
    return result


def example():
    data = json.loads(Path(__file__).with_name("shared.json").read_text())
    radii, _, lengths = check(data)
    assert radii == [Numeral("1/5")]*2 and lengths[-1] == Numeral("24/25")
    for value in ("25/36", "3/4", "0", "-1/100"):
        data["edges"][-1][0] = value
        assert solve(data) is None
    data["edges"][-1][0] = str(sp.Rational(25, 36)-sp.Rational(1, 10**25))
    check(data)
    data["edges"][-1][0] = str(sp.Rational(25, 36)+sp.Rational(1, 10**25))
    assert solve(data) is None
    # Each separate port can support 3/4 even when the common edge cannot.
    data["edges"][-1:] = [["3/4", [i, "C"]] for i in (0, 1)]
    check(data)
    flat = deepcopy(data)
    flat["shapes"][0] = [1, 1, "1/2"]
    assert solve(flat) is None
    for f in ("0", "1", "2"):
        data["shapes"][0][-1] = f
        assert solve(data) is None
    for bad in (
        [["1/2", [0, "A"]]],
        [["1/2", [0, "A"], [0, "B"]], ["1/2", [0, "C"]]],
        [["1/2", [0, "A"]], ["1/2", [0, "A"]], ["1/2", [0, "C"]]],
    ):
        try:
            solve({"shapes": [data["shapes"][1]], "edges": bad})
        except ValueError:
            pass
        else:
            raise AssertionError("accepted malformed incidences")


def random_instance(rng, n):
    def sample():
        return sp.Rational(rng.randrange(1, 20), 20)
    shapes, gains = [], []
    for i in range(n):
        q = [sample() for _ in range(4)]
        if rng.random() < .5:
            q[2+rng.randrange(2)] = sp.Integer(1)
        shape, gain = forward(q)
        shapes.append(list(map(str, shape)))
        gains.append(gain)

    def edge(ends):
        weight = sample()
        for i, t in ends:
            weight *= gains[i][t]
        return [str(weight), *ends]

    free = [[0, t] for t in "ABC"]
    edges = []
    for j in range(1, n):
        parent = free.pop(rng.randrange(len(free)))
        ports = [[j, t] for t in "ABC"]
        child = ports.pop(rng.randrange(3))
        ends = [parent, child]
        rng.shuffle(ends)
        edges.append(edge(ends))
        free.extend(ports)
    edges.extend(edge([end]) for end in free)
    rng.shuffle(edges)
    return {"shapes": shapes, "edges": edges}


def compare_one(data):
    (shape,), edges = parse(data)
    m = {ends[0][1]: w for w, ends in edges}
    b, c, d = (m[t] for t in "ABC")
    u, v, w = shape
    o = (b*c*u, b, c, d, b*d*v, c*d*w)
    assert (solve(data) is not None) == local_solve(o).feasible


if __name__ == "__main__":
    example()
    rng = random.Random(4821)
    for _ in range(12):
        data = random_instance(rng, 1)
        check(data)
        compare_one(data)
        data["edges"][0][0] = "2"
        compare_one(data)
    for n in (2, 2, 3, 3, 4, 5):
        data = random_instance(rng, n)
        check(data)
        invalid = deepcopy(data)
        invalid["edges"][0][0] = "2"
        assert solve(invalid) is None
    print("Forest projection, joint bounds, endpoint tests and exact reconstruction passed.")
