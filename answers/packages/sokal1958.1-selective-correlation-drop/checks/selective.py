"""Selective upper-tail probabilities for the Sokal–Michener admission drop.

Rows are taxa, columns are complete, equally weighted numeric characters.
The input step is the number of taxa after admission (at least three).
The numerical null is an independent spherical candidate; this is not a
distribution-free same-group membership test.
"""
import argparse
from dataclasses import dataclass
from itertools import combinations
from math import copysign, inf, isfinite, sqrt
import numpy as np
from scipy.special import betainc


def standardize(rows):
    values = np.asarray(rows, dtype=float)
    if values.ndim != 2 or values.shape[1] < 3 or not np.isfinite(values).all():
        raise ValueError("provide finite rows with at least three characters")
    centered = values - values.mean(axis=1, keepdims=True)
    norms = np.linalg.norm(centered, axis=1, keepdims=True)
    if (norms == 0).any():
        raise ValueError("constant rows have undefined Pearson correlation")
    return centered / norms


def trajectory(data, step):
    if not 3 <= step <= len(data):
        raise ValueError("the admission step must be between three and the number of taxa")
    pairs = list(combinations(range(len(data)), 2))
    seed = max(pairs, key=lambda pair: data[pair[0]] @ data[pair[1]])
    order = list(seed)
    levels = [data[seed[0]] @ data[seed[1]]]
    while len(order) < step:
        center = data[order].mean(axis=0)
        pool = [i for i in range(len(data)) if i not in order]
        entrant = max(pool, key=lambda i: data[i] @ center)
        levels.append(data[entrant] @ center)
        order.append(entrant)
    return order, levels


@dataclass
class Meridian:
    data: np.ndarray
    order: list
    axis: np.ndarray
    azimuth: np.ndarray

    def edge(self, i, j):
        target = self.order[-1]
        if target in (i, j):
            other = self.data[j if i == target else i]
            return np.array([0., self.axis @ other, self.azimuth @ other])
        return np.array([self.data[i] @ self.data[j], 0., 0.])

    def rules(self):
        """Triples give numerator coefficients in descending powers of z."""
        def compare(winner, pool, score):
            winner_score = score(winner)
            for rival in pool:
                if rival != winner:
                    c, a, b = winner_score - score(rival)
                    yield (c-a, 2*b, c+a), rival < winner

        seed = tuple(self.order[:2])
        pairs = list(combinations(range(len(self.data)), 2))
        yield from compare(seed, pairs, lambda pair: self.edge(*pair))
        group = list(seed)
        for winner in self.order[2:]:
            pool = [i for i in range(len(self.data)) if i not in group]
            yield from compare(winner, pool,
                               lambda i: np.mean([self.edge(i, j) for j in group], axis=0))
            group.append(winner)

    def rerun(self, z):
        data = self.data.copy()
        if z <= 1:
            c = (1-z*z)/(1+z*z)
            s = 2*z/(1+z*z)
        else:
            iz = 1/z
            c = (iz*iz-1)/(1+iz*iz)
            s = 2*iz/(1+iz*iz)
        data[self.order[-1]] = c*self.axis + s*self.azimuth
        return trajectory(data, len(self.order))[0] == self.order


def positive_roots(coefficients):
    a, b, c = coefficients
    if a == 0:
        return [-c/b] if b != 0 and -c/b > 0 else []
    discriminant = b*b-4*a*c
    if discriminant < 0:
        return []
    if discriminant == 0:
        return [-b/(2*a)] if -b/(2*a) > 0 else []
    q = -(b + copysign(sqrt(discriminant), b)) / 2
    return [z for z in (q/a, c/q) if z > 0 and isfinite(z)]


def allows(rules, z):
    for (a, b, c), strict in rules:
        value = (a*z+b)*z+c if z <= 1 else a+(b+c/z)/z
        if value < 0 or (strict and value == 0):
            return False
    return True


def intervals(rules):
    changes = {0.: 0, inf: 0}
    for rule in rules:
        cuts = [0., *sorted(set(positive_roots(rule[0]))), inf]
        for lo, hi in zip(cuts, cuts[1:]):
            mid = lo/2+hi/2 if isfinite(hi) else 2*lo+1
            if not allows([rule], mid):
                changes[lo] = changes.get(lo, 0) + 1
                changes[hi] = changes.get(hi, 0) - 1
    edges = sorted(changes)
    violations = 0
    for lo, hi in zip(edges, edges[1:]):
        violations += changes[lo]
        if violations == 0:
            yield lo, hi


def angle_mass(lo, hi, shape):
    """Beta mass on an interval of z, avoiding subtraction near the upper beta tail."""
    if hi <= lo:
        return 0.
    if hi <= 1:
        def small(z):
            return z*z/(1+z*z)
        return betainc(shape, shape, small(hi)) - betainc(shape, shape, small(lo))
    if lo >= 1:
        def small(z):
            iz = 1/z
            return iz*iz/(1+iz*iz)
        return betainc(shape, shape, small(lo)) - betainc(shape, shape, small(hi))
    return angle_mass(lo, 1, shape) + angle_mass(1, hi, shape)


def calculate(rows, step):
    data = standardize(rows)
    order, levels = trajectory(data, step)
    center = data[order[:-1]].mean(axis=0)
    rho = np.linalg.norm(center)
    if rho == 0:
        return {"null_model": "Independent spherical candidate; zero resultant gives a constant drop",
                "order": order, "drop": levels[-2], "conditional_tail": 1.,
                "constant_drop": True}
    axis = center / rho
    target = data[order[-1]]
    axial = np.clip(axis @ target, -1., 1.)
    transverse = target - axial*axis
    sine = np.linalg.norm(transverse)
    if sine < 1e-12:
        raise ValueError("candidate is at a polar endpoint; transverse azimuth is undefined")
    meridian = Meridian(data, order, axis, transverse/sine)
    rules = list(meridian.rules())
    kept = list(intervals(rules))
    z = sine/(1+axial) if axial >= 0 else (1-axial)/sine
    shape = (data.shape[1]-2)/2
    mass = sum(angle_mass(lo, hi, shape) for lo, hi in kept)
    if mass <= 0:
        raise ValueError("the specified selection event has zero numerical mass")
    numerator = sum(angle_mass(max(lo, z), hi, shape) for lo, hi in kept)
    return {"null_model": "Independent spherical candidate, conditional on the prefix and transverse direction",
            "order": order, "drop": levels[-2]-levels[-1], "selection_mass": mass,
            "conditional_tail": numerator/mass, "fixed_group_tail": angle_mass(z, inf, shape),
            "intervals": kept, "meridian": meridian}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("csv", nargs="?", help="numeric CSV, one row per taxon, no header")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--step", type=int, help="size after the admission being tested (default 4)")
    mode.add_argument("--scan", type=float, metavar="ALPHA",
                      help="stop at the first boundary using equal familywise error spending")
    args = parser.parse_args()
    rows = (np.loadtxt(args.csv, delimiter=",", ndmin=2) if args.csv
            else np.random.default_rng(1958).normal(size=(6, 7)))
    if args.scan is not None:
        if not 0 < args.scan < 1 or len(rows) < 3:
            raise ValueError("scanning requires an interior level and at least three taxa")
        print("Scan calibration assumes a joint null of independent spherical rows.")
        budget = args.scan / (len(rows)-2)
        for step in range(3, len(rows)+1):
            result = calculate(rows, step)
            if result["conditional_tail"] <= budget:
                print(f"First significant drop on admitting taxon {result['order'][-1]} "
                      f"at size {step}. Retain {result['order'][:-1]}.")
                return
        print(f"No drop crossed the per-step level {budget:g}.")
        return
    report = calculate(rows, 4 if args.step is None else args.step)
    for key, value in report.items():
        if key != "meridian":
            print(f"{key}: {value}")


if __name__ == "__main__":
    main()
