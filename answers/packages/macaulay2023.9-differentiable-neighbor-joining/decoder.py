"""Finite-temperature neighbor joining with exact directional derivatives."""
from dataclasses import dataclass
from itertools import combinations
from math import acosh, exp, fsum, log, log1p, sqrt
from random import Random


@dataclass(frozen=True)
class Dual:
    value: float
    velocity: float = 0.0

    def __add__(self, other):
        return Dual(self.value + other.value, self.velocity + other.velocity)

    def __sub__(self, other):
        return Dual(self.value - other.value, self.velocity - other.velocity)

    def scale(self, factor):
        return Dual(self.value * factor, self.velocity * factor)


ZERO = Dual(0.0)


def distances(points, velocities):
    """Future-sheet coordinates (sqrt(1+|z|²),z) in curvature −1."""
    if len(points) < 3 or len(points) != len(velocities):
        raise ValueError("supply a velocity for each of at least three taxa")
    dim = len(points[0])
    if any(len(z) != dim for z in [*points, *velocities]):
        raise ValueError("all coordinates and velocities need the same dimension")

    def dot(x, y):
        return fsum(a*b for a, b in zip(x, y))

    time = [sqrt(1+dot(z, z)) for z in points]
    speed = [dot(z, v)/t for z, v, t in zip(points, velocities, time)]
    result = {}
    for i, j in combinations(range(len(points)), 2):
        g = time[i]*time[j]-dot(points[i], points[j])
        if g <= 1:
            raise ValueError("the distance derivative requires distinct taxa")
        dg = (speed[i]*time[j]+time[i]*speed[j]
              -dot(velocities[i], points[j])-dot(points[i], velocities[j]))
        result[i, j] = Dual(acosh(g), dg/sqrt((g-1)*(g+1)))
    return result


def get(table, a, b):
    if a == b:
        return ZERO
    return table[min(a, b), max(a, b)]


def choices(table, active, beta):
    size = len(active)
    rows = {i: sum((get(table, i, j) for j in active), ZERO) for i in active}
    pairs = list(combinations(active, 2))
    scores = [get(table, i, j).scale(size-2)-rows[i]-rows[j] for i, j in pairs]
    offset = min(s.value for s in scores)
    weights = [exp(-beta*(s.value-offset)) for s in scores]
    normalizer = fsum(weights)
    probs = [w/normalizer for w in weights]
    mean_speed = fsum(w*s.velocity for w, s in zip(probs, scores))
    return rows, [(p, w, -beta*(s.velocity-mean_speed)) for p, w, s in zip(pairs, probs, scores)]


def merge(table, active, rows, p, u):
    a, b = p
    shared = get(table, a, b)
    left = (shared + (rows[a]-rows[b]).scale(1/(len(active)-2))).scale(.5)
    rest = [i for i in active if i != a and i != b]
    reduced = {(i, j): get(table, i, j) for i, j in combinations(rest, 2)}
    for i in rest:
        reduced[i, u] = (get(table, a, i)+get(table, b, i)-shared).scale(.5)
    return reduced, rest+[u], [(u, a, left), (u, b, shared-left)]


def traces(table, n, beta, rng=None):
    """Yield (probability, d log probability, edges, joins); rng selects a single trace."""
    if beta < 0:
        raise ValueError("inverse temperature must be nonnegative")

    def visit(d, active, parent, probability, log_speed, edges, history):
        if len(active) == 3:
            a, b, c = active
            ab, ac, bc = get(d, a, b), get(d, a, c), get(d, b, c)
            edge_a = (ab+ac-bc).scale(.5)
            final = [(parent, a, edge_a), (parent, b, ab-edge_a), (parent, c, ac-edge_a)]
            yield probability, log_speed, edges+final, history
            return
        rows, options = choices(d, active, beta)
        if rng is not None:
            options = rng.choices(options, weights=[opt[1] for opt in options], k=1)
        for pair, prob, derivative in options:
            small, rest, limbs = merge(d, active, rows, pair, parent)
            yield from visit(small, rest, parent+1, probability*prob, log_speed+derivative,
                             edges+limbs, history+[pair])
    yield from visit(table, list(range(n)), n, 1., 0., [], [])


def positive_limb(raw, stiffness=8.0):
    """Smooth positive branch transform with a stable softplus and its derivative."""
    z = stiffness*raw.value
    h = exp(-abs(z))
    value = (max(z, 0.)+log1p(h))/stiffness
    slope = (1. if z >= 0 else h)/(1+h)
    return Dual(value, slope*raw.velocity)


def jc_likelihood(edges, sequences):
    """Stationary four-state Jukes–Cantor pruning, with the chain rule at each edge."""
    columns = len(sequences[0])
    if not columns or any(len(s) != columns for s in sequences):
        raise ValueError("supply a nonempty rectangular alignment")
    states = "ACGT"
    if any(set(s)-set(states) for s in sequences):
        raise ValueError("the reference likelihood uses only the four resolved states")
    ell = 0.
    d_ell = 0.
    for site in range(columns):
        messages = {i: [Dual(float(c == s[site])) for c in states] for i, s in enumerate(sequences)}
        for parent, child, raw in edges:
            branch = positive_limb(raw)
            decay = exp(-4*branch.value/3)
            d_decay = -4*decay*branch.velocity/3
            child_vec = messages[child]
            avg = sum(child_vec, ZERO).scale(.25)
            combined = messages.setdefault(parent, [Dual(1.) for _ in states])
            for r, previous in enumerate(combined):
                contrast = child_vec[r]-avg
                contribution = avg+contrast.scale(decay)
                derivative = contribution.velocity+d_decay*contrast.value
                combined[r] = Dual(previous.value*contribution.value,
                                   previous.velocity*contribution.value+previous.value*derivative)
        root = edges[-1][0]
        value = sum(messages[root], ZERO).scale(.25)
        ell += log(value.value)
        d_ell += value.velocity/value.value
    likelihood = exp(ell)
    return Dual(likelihood, likelihood*d_ell)


def marginal(points, velocities, sequences, beta):
    """Exact finite trace sum; returns its log and the directional log derivative."""
    d = distances(points, velocities)
    contributions = []
    for probability, dlogp, edges, _ in traces(d, len(points), beta):
        like = jc_likelihood(edges, sequences)
        contributions.append(Dual(probability*like.value,
                                  probability*(like.velocity+dlogp*like.value)))
    total = sum(contributions, ZERO)
    return log(total.value), total.velocity/total.value


def sample_likelihood_gradient(points, velocities, sequences, beta, seed):
    """One unbiased gradient sample for the unlogged marginal likelihood."""
    d = distances(points, velocities)
    _, dlogp, edges, _ = next(traces(d, len(points), beta, Random(seed)))
    value = jc_likelihood(edges, sequences)
    return value.value, value.velocity+dlogp*value.value
