"""Likelihood and holdout certificates for finite pair-alignment path models."""

from dataclasses import dataclass
from decimal import Decimal
from itertools import product

from interval import Interval, four, isum, one, two, zero


@dataclass(frozen=True)
class Edge:
    target: int
    features: tuple[int, ...]
    allowed: bool = True


@dataclass(frozen=True)
class Example:
    edges: tuple[tuple[Edge, ...], ...]
    dimension: int

    def __post_init__(self):
        if self.dimension < 1 or len(self.edges) < 2:
            raise ValueError("expected a nonempty feature space and distinct source and sink")
        for start, edges in enumerate(self.edges):
            for edge in edges:
                if not start < edge.target < len(self.edges) or len(edge.features) != self.dimension:
                    raise ValueError("edges must be topological and have the same feature dimension")

    def domain(self, allowed_only):
        """Exact path count and coordinate widths via integer DP."""
        counts = [0] * len(self.edges)
        counts[0] = 1
        lower = [None] * len(self.edges)
        upper = [None] * len(self.edges)
        lower[0] = upper[0] = (0,) * self.dimension
        for i, edges in enumerate(self.edges):
            if counts[i] == 0:
                continue
            for edge in edges:
                if allowed_only and not edge.allowed:
                    continue
                j = edge.target
                lo = tuple(a + b for a, b in zip(lower[i], edge.features))
                hi = tuple(a + b for a, b in zip(upper[i], edge.features))
                if counts[j] > 0:
                    lo = tuple(map(min, zip(lo, lower[j])))
                    hi = tuple(map(max, zip(hi, upper[j])))
                counts[j] += counts[i]
                lower[j], upper[j] = lo, hi
        if counts[-1] == 0:
            raise ValueError("no path through this model or annotation")
        return counts[-1], tuple(hi - lo for lo, hi in zip(lower[-1], upper[-1]))

    def moments(self, weights, allowed_only):
        """Enclose the partition and first feature moment without listing paths."""
        dimension = self.dimension
        partitions = [zero] * len(self.edges)
        numbers = [[zero] * dimension for _ in self.edges]
        reachable = [False] * len(self.edges)
        partitions[0] = one
        reachable[0] = True
        for i, edges in enumerate(self.edges):
            if not reachable[i]:
                continue
            for edge in edges:
                if allowed_only and not edge.allowed:
                    continue
                j = edge.target
                features = tuple(Interval.point(value) for value in edge.features)
                factor = isum(w * f for w, f in zip(weights, features)).exp()
                added = factor * partitions[i]
                partitions[j] = partitions[j] + added
                numbers[j] = [
                    total + factor * incoming + added * feature
                    for total, incoming, feature in zip(numbers[j], numbers[i], features)
                ]
                reachable[j] = True
        if not reachable[-1]:
            raise ValueError("no path through this model or annotation")
        return partitions[-1], tuple(v / partitions[-1] for v in numbers[-1])

    def loss(self, weights):
        all_partition, all_mean = self.moments(weights, False)
        good_partition, good_mean = self.moments(weights, True)
        value = all_partition.ln() - good_partition.ln()
        gradient = tuple(a - b for a, b in zip(all_mean, good_mean))
        return value, gradient


def evaluate(examples, weights):
    results = [example.loss(weights) for example in examples]
    return isum(value for value, _ in results), tuple(
        isum(gradient[j] for _, gradient in results) for j in range(len(weights))
    )


def weighted_norm(values, curvature):
    return isum(value.square() / scale for value, scale in zip(values, curvature)).sqrt()


@dataclass(frozen=True)
class PreparedAnchor:
    weights: tuple[Interval, ...]
    domains: tuple
    at_zero: Interval
    train_gradient: tuple[Interval, ...]
    validation_value: Interval
    validation_gradient: tuple[Interval, ...]
    validation_widths: tuple


def prepare_anchor(training, holdout, anchor):
    """Compute the sufficient statistics shared by every box at this anchor."""
    dimension = len(anchor)
    if not dimension or not training or any(ex.dimension != dimension for ex in (*training, *holdout)):
        raise ValueError("training examples and vectors must share a positive dimension")
    anchor = tuple(Interval.point(v) for v in anchor)
    domains = tuple((ex.domain(False), ex.domain(True)) for ex in training)
    at_zero = isum(
        (Interval.point(count) / Interval.point(good_count)).ln()
        for (count, _), (good_count, _) in domains if count > good_count
    )
    _, train_gradient = evaluate(training, anchor)
    value, validation_gradient = evaluate(holdout, anchor)
    validation_widths = tuple(ex.domain(False)[1] for ex in holdout)
    return PreparedAnchor(anchor, domains, at_zero, train_gradient, value,
                          validation_gradient, validation_widths)


def box_certificate(prepared, lower, upper):
    """Enclose the held-out loss of every trained optimum in a penalty box."""
    anchor = prepared.weights
    dimension = len(anchor)
    if len(lower) != dimension or len(upper) != dimension:
        raise ValueError("penalty box and anchor dimensions differ")
    lower = tuple(Interval.point(v) for v in lower)
    upper = tuple(Interval.point(v) for v in upper)
    if any(a.lo <= 0 or a.lo > b.hi for a, b in zip(lower, upper)):
        raise ValueError("each penalty interval must have positive endpoints in order")

    minimum_penalty = Interval.point(min(v.lo for v in lower))
    norm_anchor = weighted_norm(anchor, (one,) * dimension)
    radius = Interval.point(
        max(norm_anchor.hi, (two * prepared.at_zero / minimum_penalty).sqrt().hi)
    )

    penalties = [zero] * dimension
    for (count, width), (good_count, good_width) in prepared.domains:
        if count == good_count or not any(good_width):
            continue
        odds = (
            Interval.point(count - good_count) / Interval.point(good_count)
            * (radius * Interval.point(sum(width))).exp()
        )
        # t/(1+t) is increasing. Evaluate it at an upper enclosure of the odds.
        upper_odds = Interval.point(odds.hi)
        bad_mass_bound = upper_odds / (one + upper_odds)
        scaled = bad_mass_bound * Interval.point(sum(good_width)) / four
        for j, spread in enumerate(good_width):
            penalties[j] = penalties[j] + scaled * Interval.point(spread)

    curvature = tuple(Interval.point((a - b).lo) for a, b in zip(lower, penalties))
    if any(scale.lo <= 0 for scale in curvature):
        return None

    residuals = [
        Interval.point(max((g + a * w).magnitude().hi, (g + b * w).magnitude().hi))
        for g, a, b, w in zip(prepared.train_gradient, lower, upper, anchor)
    ]
    rho = weighted_norm(residuals, curvature)

    validation_curvature = []
    for j, scale in enumerate(curvature):
        width_square = sum(sum(width) * width[j] for width in prepared.validation_widths)
        validation_curvature.append((Interval.point(width_square) / (four * scale)).hi)
    validation_curvature = Interval.point(max(validation_curvature))
    error = (
        weighted_norm(prepared.validation_gradient, curvature) * rho
        + validation_curvature * rho.square() / two
    )
    error = Interval.point(error.hi)
    value = prepared.validation_value
    return {
        "loss": Interval(max(Decimal(0), (value - error).lo), (value + error).hi),
        "curvature": tuple(value.lo for value in curvature),
        "parameter_error": rho.hi,
        "outer_error": error.hi,
    }


def one_feature_alignment(length_x, length_y, required):
    """A synthetic grid model. Only diagonal moves carry a match feature."""
    vertices = list(product(range(length_x + 1), range(length_y + 1)))
    vertex_index = {v: i for i, v in enumerate(vertices)}
    allowed_x = dict(required)
    allowed_y = {j: i for i, j in required}
    edges = []
    for i, j in vertices:
        outgoing = []
        for dx, dy in ((1, 0), (0, 1), (1, 1)):
            target = (i + dx, j + dy)
            if target not in vertex_index:
                continue
            need_x = dx and target[0] in allowed_x
            need_y = dy and target[1] in allowed_y
            matches = dx and dy and target in required
            outgoing.append(Edge(vertex_index[target], (dx * dy,), bool(matches or not (need_x or need_y))))
        edges.append(tuple(outgoing))
    return Example(tuple(edges), 1)
