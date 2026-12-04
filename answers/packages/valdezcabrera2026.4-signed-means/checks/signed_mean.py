"""Exact Fréchet statistics in the protected signed-pendant chart."""

from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as Q
import json


def squared_norm(values):
    return sum(x*x for x in values)


def squared_distance(left, right):
    return squared_norm(a - b for a, b in zip(left, right, strict=True))


@dataclass(frozen=True)
class Core:
    anchor_pendant: Q
    carriers: tuple

    def certificate(self, points):
        radius_squared = max(map(squared_norm, points))
        if self.anchor_pendant <= 0 or any(min(edges) <= 0 for edges in self.carriers):
            raise ValueError("Core lengths must be positive")
        protected = min(self.anchor_pendant, *(min(a, b) for a, b, _ in self.carriers))
        if protected**2 <= 9 * radius_squared:
            raise ValueError("The global certificate needs protected lengths greater than three sample radii")
        return radius_squared

    def state(self, pendant, sides=None):
        """Encode the weighted tree by its leaf set and positive canonical splits."""
        leaves, splits = {"anchor"}, {frozenset({"anchor"}): self.anchor_pendant}
        if sides is None:
            sides = tuple((x > 0) - (x < 0) for x in pendant)
        for i, (value, side, (a, b, separator)) in enumerate(
                zip(pendant, sides, self.carriers, strict=True)):
            A, B = {f"{i}:a1", f"{i}:a2"}, {f"{i}:b1", f"{i}:b2"}
            C, x = f"{i}:c", f"{i}:x"
            group = A | B | {C}
            for leaf in group:
                splits[frozenset({leaf})] = self.anchor_pendant
            if side:
                group |= {x}
                if value:
                    splits[frozenset({x})] = abs(value)
            leaves.update(group)
            splits[frozenset(group)] = separator
            splits[frozenset(A | ({x} if side > 0 else set()))] = a
            splits[frozenset(B | ({x} if side < 0 else set()))] = b
        return leaves, splits


def weighted_statistics(points, weights):
    total = sum(weights)
    if any(w <= 0 for w in weights):
        raise ValueError("Every sample weight must be positive")
    weights = tuple(w / total for w in weights)
    d = len(points[0])
    mean = tuple(sum(w * point[i] for point, w in zip(points, weights, strict=True))
                 for i in range(d))
    variance = sum(w * squared_distance(point, mean)
                   for point, w in zip(points, weights, strict=True))
    covariance = tuple(tuple(
        sum(w * (point[i] - mean[i]) * (point[j] - mean[j])
            for point, w in zip(points, weights, strict=True))
        for j in range(d)) for i in range(d))
    return mean, variance, covariance


def report(data):
    core = Core(Q(data["anchor_pendant"]), tuple(
        (Q(m["left"]), Q(m["right"]), Q(m["separator"])) for m in data["modules"]
    ))
    points = tuple(tuple(map(Q, row["coordinates"])) for row in data["samples"])
    if len(core.carriers) < 2 or not points or any(len(x) != len(core.carriers) for x in points):
        raise ValueError("Need sample coordinates for at least two specified modules")
    weights = tuple(Q(row.get("weight", 1)) for row in data["samples"])
    r2 = core.certificate(points)
    mean, variance, covariance = weighted_statistics(points, weights)
    leaves, splits = core.state(mean)
    return {
        "mean": [str(x) for x in mean],
        "frechet_variance": str(variance),
        "covariance": [[str(x) for x in row] for row in covariance],
        "sample_radius_squared": str(r2),
        "mean_tree": {"leaves": sorted(leaves),
                      "splits": [{"side": sorted(split), "length": str(length)}
                                 for split, length in sorted(splits.items(),
                                                             key=lambda item: sorted(item[0]))]},
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON file with a protected core and signed samples")
    args = parser.parse_args()
    with open(args.input, encoding="utf-8") as stream:
        print(json.dumps(report(json.load(stream))))


if __name__ == "__main__":
    main()
