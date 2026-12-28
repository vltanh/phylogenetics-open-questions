"""Confidence sets and moment estimates from estimated ultrametric genealogies."""

import argparse
from dataclasses import asdict, dataclass
import json
from math import exp, fsum, isfinite, log, sqrt
from pathlib import Path


@dataclass(frozen=True)
class Network:
    hybrid: int
    root: float
    left: float
    right: float
    join: float
    share: float
    compression: float

    def __post_init__(self):
        if (type(self.hybrid) is not int or self.hybrid not in (0, 1, 2)
                or not 0 < self.join < min(self.left, self.right)
                or not max(self.left, self.right) < self.root < float("inf")
                or not (0 < self.share < 1 and 0 < self.compression < 1)):
            raise ValueError("Network or compression outside the admissible domain.")


PAIRS = [("B0", "C0"), ("C0", "A0"), ("A0", "B0"),
         ("A0", "A1"), ("B0", "B1"), ("C0", "C1")]


def extract(tree):
    """Read [age, left, right] internal nodes and unique leaf names."""
    observations = {}

    def visit(node):
        if isinstance(node, str):
            return {node}, 0.0
        age, left, right = node
        a, x = visit(left)
        b, y = visit(right)
        if a & b or not max(x, y) <= age < float("inf"):
            raise ValueError("Duplicate tips or an invalid estimated node age.")
        for p, q in PAIRS:
            if (p in a and q in b) or (q in a and p in b):
                observations[p, q] = age
        return a | b, age

    leaves, _ = visit(tree)
    if leaves != set().union(*map(set, PAIRS)):
        raise ValueError("Expected A0, A1, B0, B1, C0, C1.")
    return tuple(observations[pair] for pair in PAIRS)


def pair_value(net, i, meet):
    """Apply the pair-coalescent identity to a translated scalar test."""
    j = (i % 3 - net.hybrid) % 3
    g = net.share
    if i >= 3:
        if j:
            return meet(0)
        return meet(0) - 2*g*(1-g)*exp(-net.join)*(meet(net.join)-meet(net.root))
    if not j:
        return meet(net.root)
    left = j == 1
    p = g if left else 1-g
    return p*meet(net.left if left else net.right) + (1-p)*meet(net.root)


def signature(net):
    result = [0.0]
    for i in range(6):
        for s in (1, 2):
            def meet(t):
                return exp(-s * net.compression * t) / (1+s*net.compression)

            result.append(pair_value(net, i, meet))
    return result


def scores(row, shift):
    shifted = [max(0.0, y-shift) for y in row]
    return [float(shifted[0] == 0)] + [exp(-s*y) for y in shifted for s in (1, 2)]


def summary(rows, step):
    if not rows or not 0 < step < float("inf"):
        raise ValueError("Supply observations and a positive loss step.")
    for y in rows:
        if len(y) != 6 or not all(isfinite(t) and t >= 0 for t in y):
            raise ValueError("Expected nonnegative finite estimates for BC, CA, AB, AA, BB, CC.")
    return tuple([fsum(col)/len(rows) for col in zip(*(scores(y, shift) for y in rows))]
                 for shift in (0, step))


def admissible_rate(means, net, radius):
    """Return the closure of the feasible rate interval inside (0,1)."""
    if radius < 0:
        raise ValueError("Radius must be nonnegative.")
    low, high = 0.0, 1.0
    for a, b, m in zip(*means, signature(net)):
        # Each residual is affine in the candidate geometric parameter.
        slope, offset = m-b, a-m
        if not slope:
            if abs(offset) > 2*radius:
                return None
            continue
        u, v = sorted(((-2*radius-offset)/slope, (2*radius-offset)/slope))
        low, high = max(low, u), min(high, v)
        if low > high or high <= 0 or low >= 1:
            return None
    return low, high


def point(means):
    """Analytic inversion followed by bisection of the twin equation."""
    a, b = means
    if not 0 < a[0] < b[0]:
        raise ValueError("The empirical zero ratio is outside (0,1).")
    rho = a[0] / b[0]
    m = [(x-rho*y)/(1-rho) for x, y in zip(a[1:], b[1:])]
    if any(not 0 < value < 1 for value in m):
        raise ValueError("Moment estimates outside (0,1).")
    hybrid = min(range(3), key=lambda i: m[2*i])
    u, v = m[2*hybrid:2*hybrid+2]
    excess = v/(u*u)-1
    if excess <= 0:
        raise ValueError("Cannot identify a positive compression.")
    beta = excess + sqrt(excess*excess + excess)
    if not 0 < beta < 1:
        raise ValueError("Compression estimate outside (0,1).")
    x = (1+beta)*u
    if not 0 < x < 1:
        raise ValueError("The root estimate is inadmissible.")

    def parent(j):
        i = (hybrid+j) % 3
        gap = (1+beta)*m[2*i]-x
        if gap <= 0:
            raise ValueError("The basal minimum is unresolved.")
        y = ((1+2*beta)*m[2*i+1]-x*x)/gap-x
        if not x < y < 1:
            raise ValueError("A parental age estimate is inadmissible.")
        return -log(y)/beta, gap/(y-x)

    left, share = parent(1)
    right, alternative = parent(2)
    if not 0 < share < 1:
        raise ValueError("Inheritance estimate outside (0,1).")
    target = 1-(1+beta)*m[2*(hybrid+3)]

    def delay(t):
        return 2*share*(1-share)*exp(-t)*(exp(-beta*t)-x)

    lo, hi = 0.0, min(left, right)
    if not delay(hi) < target < delay(lo):
        raise ValueError("Twin score outside the hybrid interval.")
    for _ in range(64):
        mid = (lo+hi)/2
        if delay(mid) > target:
            lo = mid
        else:
            hi = mid
    net = Network(hybrid, -log(x)/beta, left, right, (lo+hi)/2, share, beta)
    return {"network": asdict(net), "rho": rho, "share_sum_error": share+alternative-1}


def infer(spec):
    if ("trees" in spec) == ("ages" in spec):
        raise ValueError("Supply either trees or pair ages.")
    rows = [extract(t) for t in spec["trees"]] if "trees" in spec else spec["ages"]
    means = summary(rows, spec["step"])
    alpha = spec.get("alpha", 0.05)
    if not 0 < alpha <= 1:
        raise ValueError("Failure level outside (0,1].")
    radius = sqrt((log(4*len(means[0]))-log(alpha))/(2*len(rows)))
    candidates = [{"network": net, "rho_interval": admissible_rate(means, Network(**net), radius)}
                  for net in spec.get("candidates", [])]
    output = {"radius": radius, "scores": means, "candidate_fits": candidates}
    try:
        output["point"] = point(means)
    except (ValueError, ArithmeticError) as exc:
        output["point"] = None
        output["reason"] = str(exc)
    return output


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    data = json.loads(parser.parse_args().input.read_text())
    print(json.dumps(infer(data), indent=2, allow_nan=False))
