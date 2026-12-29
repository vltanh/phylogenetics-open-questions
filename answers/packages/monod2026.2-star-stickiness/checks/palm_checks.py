"""Independent certificate, directional, and perturbation checks on small rational trees."""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
import json
from pathlib import Path
from random import Random
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / "code"))
from compute import exhaustive, inequalities
from fan import read_palm, tangent_tests
from solve import solve


def contrast(z, y):
    r = [a - b for a, b in zip(z, y, strict=True)]
    return max(r) - min(r)


def linear(row, x):
    return sum(a * b for a, b in zip(row, x, strict=True))


def quartet(n, choice):
    pairs = tuple(combinations(range(n), 2))
    comparisons = []
    for (a, b, c, d), index in zip(combinations(range(n), 4), choice, strict=True):
        # Each partition is indexed by the partner of its first leaf.
        partitions = []
        for first in (b, c, d):
            left = frozenset((a, first))
            partitions.append(tuple(int((i in left) == (j in left))
                                    if i in (a, b, c, d) and j in (a, b, c, d) else 0
                                    for i, j in pairs))
        j, k = (index + 1) % 3, (index + 2) % 3
        for p, q in [(index, j), (j, k), (k, j)]:
            comparisons.append(tuple(x - y for x, y in zip(partitions[p], partitions[q], strict=True)))
    return tuple(comparisons)


def check_certificate(n, sample, item):
    z = tuple(map(Q, item["point"]))
    radii = tuple(map(Q, item["radii"]))
    assert z[0] == 0
    assert radii == tuple(contrast(z, y.values()) for _, y in sample)
    gradient = [Q()] * len(z) + [w * r for (w, _), r in zip(sample, radii, strict=True)]
    assert linear(gradient[len(z):], radii) == Q(item["loss"])
    rows = [(*row, *((0,) * len(sample))) for row in quartet(n, item["choices"])]
    offsets = [0] * len(rows)
    for i, (_, y) in enumerate(sample):
        data = tuple(y.values())
        for p, q in permutations(range(len(z)), 2):
            rows.append(tuple((a == p) - (a == q) for a in range(len(z))) +
                        tuple(-int(j == i) for j in range(len(sample))))
            offsets.append(data[p] - data[q])
    slacks = [b - linear(row, z + radii) for row, b in zip(rows, offsets, strict=True)]
    assert min(slacks) >= 0
    for index, multiplier in item["dual"]:
        t = Q(multiplier)
        assert 0 <= index < len(rows) and t > 0 and slacks[index] == 0
        for j, x in enumerate(rows[index]):
            gradient[j] += t * x
    assert all(v == 0 for v in gradient)


@cache
def directions(n, active):
    """Extreme rays of the tangent cone intersected with each coordinate ordering.

    A strict level jump is a positive coefficient of a nested cut. For a quartet
    there are at most two independent active forms, so an extreme ray has at
    most three jumps. Rank-one and rank-two kernels use minors directly.
    """
    result = set()
    for m in range(1, min(3, len(active) + 1) + 1):
        for levels in product(range(m + 1), repeat=n):
            if len(set(levels)) != m + 1:
                continue
            basis = tuple(tuple(int(e > i) for e in levels) for i in range(m))
            a = [tuple(linear(row, col) for col in basis) for row in active]
            if m == 1:
                candidates = [(1,)]
            elif m == 2:
                candidates = [(v, -u) for u, v in a]
            else:
                candidates = [(y*r-z*q, z*p-x*r, x*q-y*p)
                              for (x, y, z), (p, q, r) in combinations(a, 2)]
            for v in candidates:
                if max(v) < 0:
                    v = tuple(-c for c in v)
                if min(v) <= 0 or any(linear(row, v) > 0 for row in a):
                    continue
                result.add(tuple(linear(col, v) for col in zip(*basis)))
    assert result
    return result


def check_tangents(n, sample, cell):
    z = tuple(map(Q, cell["point"]))
    active = tuple(row for row in quartet(n, cell["choices"]) if not linear(row, z))
    initial = [tuple(y[e] - a for e, a in zip(y, z, strict=True)) for _, y in sample]
    weights = [w * (max(x) - min(x)) for (w, _), x in zip(sample, initial, strict=True)]
    low = [[j for j, a in enumerate(x) if a == min(x)] for x in initial]
    high = [[j for j, a in enumerate(x) if a == max(x)] for x in initial]
    strict = persistent = unique = True
    for d in directions(len(z), active):
        terms = [w * (max(d[i] for i in lo) - min(d[j] for j in hi))
                 for w, lo, hi in zip(weights, low, high, strict=True)]
        assert sum(terms) >= 0
        if not sum(terms):
            strict = False
            persistent &= not any(terms)
            if all(weights) and not any(terms):
                unique = False
    assert (strict, persistent, unique) == (cell["strict_growth"], cell["persistent_on_cone"],
                                            cell["unique_on_cone"])
    for key in ("zero_slope", "flat", "fluctuating"):
        if key + "_direction" not in cell:
            continue
        d = tuple(map(Q, cell[key + "_direction"]))
        assert max(d) > min(d) and all(linear(row, d) <= 0 for row in active)
        t = Q(1, 10**7) / (max(d) - min(d))
        values = []
        for s in (0, t, 2 * t):
            u = tuple(a + s*b for a, b in zip(z, d, strict=True))
            assert all(linear(row, u) <= 0 for row in quartet(n, cell["choices"]))
            values.append([p * contrast(u, y.values()) ** 2 for p, y in sample])
        pulls = [4*b-c-3*a for a, b, c in zip(*values)]
        assert not sum(pulls)
        if key == "fluctuating":
            assert any(pulls)
        if key == "flat":
            assert values[0] == values[1] == values[2]


def verify(spec):
    n, sample, support = read_palm(spec)
    answer = solve(spec, "palm", certificates=True)
    assert answer["support"] == support
    certs = answer["certificates"]
    assert [c["choices"] for c in certs] == ([(0,), (1,), (2,)] if n == 4 else [()])
    for c in certs:
        check_certificate(n, sample, c)
    cells = answer["cells"]
    assert [c["choices"] for c in cells] == [
        c["choices"] for c in certs if c["loss"] == answer["minimum_loss"]]
    assert min(Q(c["loss"]) for c in certs) == Q(answer["minimum_loss"])
    for cell in cells:
        check_tangents(n, sample, cell)
    return answer


def example(name):
    return json.loads((root / "examples" / (name + ".json")).read_text())


def examples():
    values = verify(example("distinct-means"))
    assert values["minimum_loss"] == "38" and not values["unique_mean"]
    assert [item["loss"] for item in values["certificates"]] == ["124/3", "38", "38"]
    assert [item["radii"] for item in values["cells"]] == [
        list("123224"), list("224123")]
    assert all(item["strict_growth"] for item in values["cells"])
    assert not values["iid_eventually_mean"]
    local = example("local-mean")
    result = verify(local)
    assert (result["loss"], result["minimum_loss"]) == ("28", "26")
    assert not result["is_mean"] and result["unique_mean"]
    _, sample, _ = read_palm(local)
    point = dict(zip(sample[0][1], local["candidate"], strict=True))
    assert tangent_tests(sample, quartet(4, (2,)), point)["strict_growth"]
    sharp = verify(example("sharp-quartet"))
    assert sharp["minimum_loss"] == "23" and sharp["perturbation_sticky"]
    assert [item["loss"] for item in sharp["certificates"]] == ["89/3", "23", "89/3"]
    assert sharp["cells"][0]["radii"] == list("3132")
    assert sharp["candidate"] == ["0", "-1", "0", "0", "-1", "0"]
    assert [item["point"] for item in values["cells"]] == [list("011102"), list("011012")]
    assert sharp["iid_eventually_unique"] and not any("0" in c["radii"] for c in sharp["cells"])
    atom = verify(example("vanishing-pull"))
    assert atom["iid_eventually_unique"] and not atom["perturbation_sticky"]
    plateau = verify(example("flat-partition"))
    assert plateau["iid_eventually_mean"] and not plateau["unique_mean"]
    fluctuating = verify(example("dominant-cherry"))
    assert fluctuating["unique_mean"] and not fluctuating["iid_eventually_mean"]
    for name in ("vanishing-pull", "sharp-quartet", "distinct-means"):
        spec = example(name)
        base = verify(spec)
        changed = {**spec, "observations": [
            {"coordinates": [x + i for x in row["coordinates"]], "weight": "1/2"}
            for i, row in enumerate(spec["observations"])]}
        changed["observations"].insert(0, {"coordinates": [0] * 6, "weight": 0})
        result = verify(changed)
        assert Q(result["minimum_loss"]) * 2 == Q(base["minimum_loss"])
        for key in ("unique_mean", "iid_eventually_mean", "iid_eventually_unique",
                    "perturbation_sticky"):
            assert result[key] == base[key]


def neighbourhood():
    spec = example("sharp-quartet")
    base = verify(spec)
    pairs = tuple(combinations(range(4), 2))
    z = tuple(map(Q, base["candidate"]))

    def translated(row, scale):
        return [x + (scale if 0 in p else 0) for p, x in zip(pairs, row, strict=True)]

    def cost(u):
        return sum(contrast(u, row["coordinates"])**2 for row in spec["observations"]) / Q(4)

    s = Q(1, 101)
    shift = {"observations": [{"coordinates": translated(row["coordinates"], -s)}
                             for row in spec["observations"]]}
    moved = verify({**spec, **shift})
    assert moved["minimum_loss"] == base["minimum_loss"] and moved["unique_mean"]
    assert contrast(z, map(Q, moved["candidate"])) == s
    assert contrast(translated(z, -s), map(Q, moved["candidate"])) == 0
    t, r = Q(1, 10**3), Q(11)
    v = translated(z, r + 1)
    a = cost(v) / t
    y = translated(z, r + 1 + a)
    contaminated = {"observations": [*spec["observations"], {"coordinates": y, "weight": 4*t}]}
    result = verify({**spec, **contaminated})
    assert Q(result["minimum_loss"]) / 4 <= cost(v) + t * a**2 < t * (1 + a)**2
    assert all(contrast(z, map(Q, cell["point"])) > r for cell in result["cells"])


def multiple_quartets():
    pairs = tuple(combinations(range(5), 2))
    for resolved in (True, False):
        def length(i, j):
            return 2 * int(0 in (i, j)) + int(resolved) * (
                int((i in (1, 2)) != (j in (1, 2))) + 3 * int((i in (3, 4)) != (j in (3, 4))))
        z = [length(i, j) for i, j in pairs]
        spec = {"leaves": 5, "space": "palm", "observations": [{"coordinates": z}]}
        result = solve(spec, certificates=True)
        _, sample, _ = read_palm(spec)
        for cert in result["certificates"]:
            check_certificate(5, sample, cert)
        assert [c["choices"] for c in result["certificates"]] == list(product(range(3), repeat=5))
        assert result["minimum_loss"] == "0" and result["unique_mean"]
        assert result["iid_eventually_unique"] and not result["perturbation_sticky"]
        assert len(result["cells"]) == (1 if resolved else 3**5)
        assert all(contrast(z, map(Q, c["point"])) == 0 for c in result["cells"])


def trials():
    rng = Random(1864)
    for n in (3, 4):
        for _ in range(18):
            rows = []
            for _ in range(rng.randint(1, 5)):
                heights = [rng.randint(-5, 5) for _ in range(n)]
                split, length = rng.randint(1, n-1), rng.randint(0, 4)
                pairs = [(heights[a] + heights[b] +
                          length * ((a in {0, split}) != (b in {0, split})))
                         for a, b in combinations(range(n), 2)]
                rows.append({"coordinates": pairs, "weight": str(Q(rng.randint(1, 5), 3))})
            verify({"leaves": n, "observations": rows})
    for coordinates in ([0, 0, 0, 0, 0, 1], [False] * 6, [0.5] * 6, [0] * 5):
        try:
            read_palm({"leaves": 4, "observations": [{"coordinates": coordinates}]})
        except ValueError:
            continue
        raise AssertionError("accepted invalid input")
    spec = {"leaves": 3, "observations": [{"coordinates": [1, 2, 0]}, {"coordinates": [3, 0, 1]}]}
    _, sample, _ = read_palm(spec)
    diag = (0, 0, 1, 1)
    x, _ = exhaustive(diag, tuple(inequalities(sample, ())))
    assert x[-1]**2 + x[-2]**2 == Q(verify(spec)["minimum_loss"])


if __name__ == "__main__":
    examples()
    neighbourhood()
    multiple_quartets()
    trials()
    print("Rational cone certificates, tangent rays and stickiness decisions agree.")
