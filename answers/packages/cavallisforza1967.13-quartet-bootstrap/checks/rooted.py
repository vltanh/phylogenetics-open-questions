"""Perturb the published Cartesian coordinates and refit each rooted form."""

from collections import Counter
from decimal import Decimal as D, localcontext
from itertools import combinations, product
import json
from pathlib import Path


ZERO, ONE = D(0), D(1)
LEAVES = tuple(tuple(map(D, row.split())) for row in
               ("0 0 0", ".9136 0 0", ".4695 .3895 0", ".0379 .0428 .4885"))
NAMES = "EBGK"


def forms():
    for i, j in combinations(range(4), 2):
        other = [t for t in range(4) if t not in (i, j)]
        for k, l in (other, other[::-1]):
            yield ((i, j), (4, k), (5, l))
    for j in (1, 2, 3):
        yield ((0, j), tuple(t for t in (1, 2, 3) if t != j), (4, 5))


def solve(edges, weights, targets):
    """Weighted normal equations for parent minus child on the internal nodes."""
    size = len(targets[0])
    mat = [[ZERO] * (3 + size) for _ in range(3)]
    for (i, j), weight, target in zip(edges, weights, targets, strict=True):
        for node, sign in ((i, 1), (j, -1)):
            if node < 4:
                continue
            row = mat[node - 4]
            row[i - 4] += sign * weight
            if j >= 4:
                row[j - 4] -= sign * weight
            for t, value in enumerate(target):
                row[3 + t] += sign * weight * value
    for i, row in enumerate(mat):
        pivot = row[i]
        assert pivot > 0
        mat[i] = [x / pivot for x in row]
        for j in range(3):
            if j != i:
                a = mat[j][i]
                mat[j] = [x - a * y for x, y in zip(mat[j], mat[i])]
    return tuple(tuple(row[3:]) for row in mat)


def start_times(children, strategy, leaves):
    if strategy == "cluster":
        nodes = [(j,) for j in range(4)]
        t = []
        for i, j in children:
            block = nodes[i] + nodes[j]
            nodes.append(block)
            sq = sum((leaves[x][r] - leaves[y][r])**2
                     for x, y in combinations(block, 2) for r in range(3))
            t.append(2 * sq / (3 * len(block)**2))
        yield tuple(t)
    elif children[-1] == (4, 5):
        yield D(".25"), D(".75"), ONE
        yield D(".75"), D(".25"), ONE
    else:
        yield ONE / 3, D(2) / 3, ONE


def fixed(leaves, edges, start, cutoff):
    targets = [leaves[j] if j < 4 else (ZERO,) * 3 for i, j in edges]
    t = (ZERO,) * 4 + start
    for step in range(1, 501):
        dt = [t[i] - t[j] for i, j in edges]
        if min(dt) <= 0:
            return "nonpositive"
        x = leaves + solve(edges, [ONE / u for u in dt], targets)
        square = [sum((a - b)**2 for a, b in zip(x[i], x[j])) for i, j in edges]
        times = solve(edges, [ONE] * len(edges), [(s,) for s in square])
        new = (ZERO,) * 4 + tuple(row[0] for row in times)
        if any(new[i] <= new[j] for i, j in edges):
            return "nonpositive"
        if max(abs(u - v) for u, v in zip(t, new)) <= cutoff:
            return (x, t, square, sum(s / u for s, u in zip(square, dt)),
                    sum(u.ln() for u in dt), step)
        t = new
    return "limit"


def dimensions(children, edges, fit):
    x, t, square, _, _, _ = fit
    group = list(NAMES)
    values = {}
    for i, (j, k) in enumerate(children, 4):
        group.append("".join(sorted(group[j] + group[k])))
        node = group[i]
        values[node + ".time"] = t[i]
        for coord, v in zip("xyz", x[i]):
            values[node + "." + coord] = v
    central = ZERO
    for (i, j), u in zip(edges, square):
        length = u.sqrt()
        values[group[j] + ".length"] = length
        side = group[j]
        if len(side) == 2:
            central += length
        else:
            tip = side if len(side) == 1 else next(k for k in NAMES if k not in side)
            key = "pendant." + tip
            values[key] = values.get(key, ZERO) + length
    pair = next(key for key in group if len(key) == 2)
    other = "".join(sorted(set(NAMES) - set(pair)))
    values["central"] = central
    values["split." + "|".join(sorted((pair, other)))] = central
    return values


def evaluate(leaves, strategy, cutoff):
    out = []
    rejected = Counter()
    for form, children in enumerate(forms(), 1):
        edges = [(i, j) for i, pair in enumerate(children, 4) for j in pair]
        for start, times in enumerate(start_times(children, strategy, leaves)):
            fit = fixed(leaves, edges, times, cutoff)
            if isinstance(fit, str):
                rejected[fit] += 1
                continue
            d, logtime = fit[3:5]
            logprior = D(2).ln() if form >= 13 else ZERO
            out.append((form, start, d, logtime, logprior, dimensions(children, edges, fit)))
    return out, rejected


def score(row, alpha):
    return row[4] - alpha * row[2] - D("1.5") * row[3]


def perturb(h):
    for leaf, axis, sign in product(range(4), range(3), (-1, 1)):
        x = [list(row) for row in LEAVES]
        x[leaf][axis] += sign * h
        yield tuple(map(tuple, x))


def winner(rows, alpha):
    if not rows:
        return None
    return max(rows, key=lambda r: (score(r, alpha), -r[0], -r[1]))


def rounded(x):
    return f"{x:.8f}"


def summary(values):
    if not values:
        return None
    m = sum(values) / len(values)
    sd = (sum((v - m)**2 for v in values) / len(values)).sqrt()
    return {"mean": rounded(m), "sd": rounded(sd)}


def distribution(fits, alpha, point):
    rows = [winner(candidates, alpha) for candidates in fits]
    chosen = [row for row in rows if row is not None]
    if not chosen:
        raise ArithmeticError("No acceptable fit under perturbations")
    keys = set(point[5]).union(*(row[5] for row in chosen))
    report = {}
    for key in sorted(keys):
        values = [row[5][key] for row in chosen if key in row[5]]
        report[key] = {
            "present": len(values),
            "conditional": summary(values),
            "zero": summary([row[5].get(key, ZERO) for row in chosen]),
        }
    return {"failure": len(rows) - len(chosen),
            "forms": dict(sorted(Counter(str(v[0]) for v in chosen).items())),
            "dimensions": report}


def experiment(precision, threshold):
    with localcontext() as ctx:
        ctx.prec = precision
        cutoff = D(threshold)
        result = {}
        for strategy in ("ordered", "cluster"):
            point, rejected = evaluate(LEAVES, strategy, cutoff)
            assert point
            fits = [{"form": r[0], "start": r[1],
                     "D": rounded(r[2]), "L": rounded(r[3]),
                     "values": {k: rounded(v) for k, v in sorted(r[5].items())}}
                    for r in point]
            out = {"fits": fits, "rejections": dict(rejected)}
            result[strategy] = out
            if strategy == "ordered":
                chosen = winner(point, ONE)
                assert chosen[0] == 15
                values = chosen[5]
                for key, value in (("BEGK.time", ".1698"), ("BG.time", ".1609"),
                                   ("EK.time", ".0694"), ("central", ".3588")):
                    assert abs(values[key] - D(value)) < D(".0003")
                other = next(r for r in point if r[0] == 6)
                for alpha in (ONE, D(".5")):
                    out["likelihood_ratio_" + str(alpha)] = rounded((
                        score(chosen, alpha) - score(other, alpha) - D(2).ln()).exp())
            for radius in (("0.005", "0.01", "0.02") if strategy == "ordered" else ("0.02",)):
                reruns = [evaluate(y, strategy, cutoff) for y in perturb(D(radius))]
                samples = [z[0] for z in reruns]
                rejections = sum((z[1] for z in reruns), Counter())
                assert not rejections["limit"]
                out[radius] = {"rejections": dict(rejections)}
                for alpha in (ONE, D(".5")):
                    out[radius][str(alpha)] = distribution(samples, alpha, winner(point, alpha))
        return result


def reproduce():
    result = experiment(36, "1e-16")
    assert result == experiment(50, "1e-22")
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    if reproduce() != json.loads(Path(__file__).with_suffix(".json").read_text()):
        raise AssertionError("Published and recomputed refits differ.")
    print("Rooted refits agree at the reported precision.")
