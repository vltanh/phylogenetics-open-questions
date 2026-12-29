"""Cut and closure tests at a specified rooted tree."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations

from star import balanced_flow, exact, extrema, half_slope, vector


def distance(x, y):
    delta = tuple(x[e] - y[e] for e in x)
    return max(delta) - min(delta)


def loss(sample, z):
    return sum((p * distance(y, z) ** 2 for p, y in sample), Fraction())


def read_sample(spec):
    n = spec["leaves"]
    sample = [(exact(row.get("weight", 1)), vector(n, row["coordinates"]))
              for row in spec["observations"]]
    if any(p < 0 for p, _ in sample) or sum(p for p, _ in sample) <= 0:
        raise ValueError("use nonnegative weights of positive total mass")
    return n, sample


def rules(n, z):
    """Premises and conclusion of each active ultrametric inequality at z."""
    result = set()
    for i, j, k in combinations(range(n), 3):
        sides = ((i, j), (i, k), (j, k))
        high = max(z[e] for e in sides)
        tied = [e for e in sides if z[e] == high]
        if len(tied) < 2:
            raise ValueError("candidate must be ultrametric")
        for e in tied:
            result.add((frozenset(tied) - {e}, e))
    return result


def closure(seed, implications):
    reached = set(seed)
    while True:
        additions = {end for start, end in implications if start <= reached}
        if additions <= reached:
            return frozenset(reached)
        reached.update(additions)


def first_proper(edges, implications):
    for e in edges:
        selected = closure([e], implications)
        if len(selected) < len(edges):
            return selected
    return None


def consecutive_gaps(values):
    levels = sorted(set(values))
    return (b - a for a, b in zip(levels, levels[1:]))


def rational_step(z, residuals, records, selected):
    """Stay within the first linearity interval of all extrema and of the tree."""
    steps = [Fraction(1), *consecutive_gaps(z.values())]
    for residual in residuals:
        steps.extend(consecutive_gaps(residual.values()))
    slope = half_slope(records, selected)
    if slope < 0:
        q = sum(row.mass * (bool(row.maximum & selected) - (row.minimum <= selected)) ** 2
                for row in records)
        steps.append(-slope / q)
    return min(steps) / 2


def witness(n, sample, z, residuals, records, selected):
    t = rational_step(z, residuals, records, selected)
    u = vector(n, [z[e] - t * (e in selected) for e in z])
    return {"pairs": sorted(selected), "step": str(t),
            "half_slope": str(half_slope(records, selected)),
            "coordinates": list(map(str, u.values())), "loss": str(loss(sample, u))}


@dataclass(frozen=True)
class Allocation:
    low: dict
    high: dict

    def json(self):
        return {name: [[a, b, str(row[a, b])] for a, b in sorted(row)]
                for name, row in (("low", self.low), ("high", self.high))}


def allocations(records, flow):
    result = []
    for i, rec in enumerate(records):
        low = {e: f for e in rec.minimum if (f := flow.get((("lo", i), ("pair", e)), 0))}
        high = {e: f for e in rec.maximum if (f := flow.get((("pair", e), ("hi", i)), 0))}
        result.append(Allocation(low, high))
    return result


def test(n, sample, z, include_flow=False):
    """Return exact certificates and resampling decisions at fixed z.

    The sample is a list of (weight, pair map) tuples. Both z and the observations
    are validated rational maps, as supplied by vector and read_sample.
    """
    residuals = [{e: y[e] - z[e] for e in z} for _, y in sample]
    records = [extrema(r, p) for r, (p, _) in zip(residuals, sample, strict=True)]
    geometry = rules(n, z)
    optimum, cut, flow = balanced_flow(records)
    result = {"candidate": list(map(str, z.values())), "loss": str(loss(sample, z)),
              "is_mean": optimum == 0}
    if optimum < 0:
        result["descent"] = witness(n, sample, z, residuals, records, closure(cut, geometry))
        result["iid_eventually_mean"] = False
        result["iid_eventually_unique"] = False
        return result
    row_flows = allocations(records, flow)
    if include_flow:
        result["allocation"] = [row.json() for row in row_flows]
    tight = geometry.copy()
    flat = geometry.copy()
    atom = False
    for rec, row in zip(records, row_flows, strict=True):
        if rec.mass == 0:
            continue
        if rec.weighted_radius == 0:
            atom = True
            continue
        tight.update((frozenset([e]), f) for e in row.low for f in rec.minimum)
        tight.update((frozenset([e]), f) for e in rec.maximum for f in row.high)
        flat.update((frozenset([e]), f) for e in rec.maximum for f in rec.minimum)
    plateau = None if atom else first_proper(z, flat)
    result["unique_rooted_mean"] = plateau is None
    if plateau is not None:
        result["flat"] = witness(n, sample, z, residuals, records, plateau)
    zero = first_proper(z, tight)
    result["strict_growth"] = zero is None
    if zero is not None:
        result["zero_slope_pairs"] = sorted(zero)
    for rec in records:
        if rec.weighted_radius > 0:
            mask = closure(rec.minimum, tight)
            if not (mask & rec.maximum):
                result["fluctuating_pairs"] = sorted(mask)
                break
    stable = "fluctuating_pairs" not in result
    result["iid_eventually_mean"] = stable
    result["iid_eventually_unique"] = stable and (atom or zero is None)
    return result
