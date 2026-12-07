"""Reference local sampler with rational rates and edge emission matrices."""

from dataclasses import dataclass
from fractions import Fraction as F
from math import factorial, lcm
from random import Random

# Sign, zero-based gap or first deleted residue, positive run length.
Event = tuple[int, int, int]
Path = tuple[Event, ...]
Word = tuple[int, ...]


def after(length: int, event: Event) -> int:
    sign, pos, count = event
    if count <= 0 or sign not in (-1, 1):
        raise ValueError("invalid event")
    if pos < 0 or pos > length or (sign == -1 and pos + count > length):
        raise ValueError("event falls outside the current sequence")
    return length + sign * count


def choose(weights, rng: Random) -> int:
    scale = lcm(*(weight.denominator for weight in weights))
    integers = [int(scale * weight) for weight in weights]
    draw = rng.randrange(sum(integers))
    for index, weight in enumerate(integers):
        if draw < weight:
            return index
        draw -= weight
    raise AssertionError("unreachable")


def geometric(ratio: F, rng: Random) -> int:
    ratio = F(ratio)
    if not 0 <= ratio < 1:
        raise ValueError("geometric continuation must lie in [0, 1)")
    count = 0
    while rng.randrange(ratio.denominator) < ratio.numerator:
        count += 1
    return count


@dataclass(frozen=True)
class Indels:
    deletion_scale: F
    extension: F
    equilibrium_ratio: F
    flanks: bool = False

    def __post_init__(self):
        for field in ("deletion_scale", "extension", "equilibrium_ratio"):
            object.__setattr__(self, field, F(getattr(self, field)))
        if self.deletion_scale <= 0 or not (0 < self.extension < 1):
            raise ValueError("positive scale and interior extension required")
        if not 0 < self.equilibrium_ratio < 1:
            raise ValueError("equilibrium ratio must belong to (0, 1)")

    def site_factor(self, remaining: int, pos: int) -> F:
        if not self.flanks:
            return F(1)
        end_count = int(pos == 0) + int(pos == remaining)
        return (1 - self.extension) ** (-end_count)

    def site_sum(self, remaining: int) -> F:
        if remaining == 0:
            return self.site_factor(0, 0)
        return 2 * self.site_factor(remaining, 0) + remaining - 1

    def deletion_rate(self, count: int) -> F:
        return self.deletion_scale * (1 - self.extension) ** 2 * self.extension ** (count - 1)

    def event_rate(self, length: int, event: Event) -> F:
        child = after(length, event)
        sign, pos, count = event
        result = self.deletion_rate(count) * self.site_factor(min(length, child), pos)
        if sign == 1:
            result *= self.equilibrium_ratio ** count
        return result

    def length_weights(self, length: int) -> list[F]:
        ratio = self.extension * self.equilibrium_ratio
        insertion = self.deletion_rate(1) * self.equilibrium_ratio / (1 - ratio)
        return [insertion * self.site_sum(length)] + [
            self.deletion_rate(count) * self.site_sum(length - count)
            for count in range(1, length + 1)
        ]

    def exit_rate(self, length: int) -> F:
        return sum(self.length_weights(length), F(0))

    def jump(self, length: int, rng: Random) -> Event:
        count = choose(self.length_weights(length), rng)
        if count:
            remaining = length - count
            pos = choose([self.site_factor(remaining, j) for j in range(remaining + 1)], rng)
            return (-1, pos, count)
        pos = choose([self.site_factor(length, j) for j in range(length + 1)], rng)
        count = 1 + geometric(self.extension * self.equilibrium_ratio, rng)
        return (1, pos, count)


def bridge(model: Indels, start: int, end: int, rho: F, rng: Random) -> Path:
    length = start
    path = []
    for _ in range(geometric(rho, rng)):
        event = model.jump(length, rng)
        path.append(event)
        length = after(length, event)
    if length != end:
        sign = 1 if length < end else -1
        path.append((sign, rng.randrange(min(length, end) + 1), abs(end - length)))
    return tuple(path)


def bridge_mass(model: Indels, start: int, end: int, rho: F, path: Path) -> F:
    rho = F(rho)
    if not 0 <= rho < 1:
        raise ValueError("geometric continuation must lie in [0, 1)")
    length = start
    step_mass = 1 - rho
    closure_mass = F(0)
    for index, event in enumerate(path):
        next_length = after(length, event)
        if index + 1 == len(path) and length != end and next_length == end:
            closure_mass = step_mass / (min(length, end) + 1)
        step_mass *= rho * model.event_rate(length, event) / model.exit_rate(length)
        length = next_length
    return closure_mass + step_mass if length == end else F(0)


def trajectory_data(model: Indels, length: int, path: Path):
    rate_product = F(1)
    exits = [model.exit_rate(length)]
    owners = list(range(length))
    for event in path:
        sign, pos, count = event
        rate_product *= model.event_rate(length, event)
        length = after(length, event)
        exits.append(model.exit_rate(length))
        if sign == -1:
            del owners[pos:pos + count]
        else:
            owners[pos:pos] = [None] * count
    return owners, exits, rate_product


def exp_minus_bounds(x: F, degree: int) -> tuple[F, F]:
    x = F(x)
    if x < 0 or degree < 0:
        raise ValueError("exponent magnitude and truncation degree must be nonnegative")
    partial = term = F(1)
    for j in range(1, degree + 1):
        term *= x / j
        partial += term
    ratio = x / (degree + 2)
    if ratio >= 1:
        return F(0), 1 / partial
    tail = term * x / (degree + 1) / (1 - ratio)
    return 1 / (partial + tail), 1 / partial


def trajectory_bounds(time: F, exits: list[F], rates: F, degree: int) -> tuple[F, F]:
    time, rates, exits = F(time), F(rates), tuple(map(F, exits))
    if not exits or min(exits) < 0 or time < 0 or rates < 0 or degree < 0:
        raise ValueError("supply nonnegative weights, a nonempty exit list, and a nonnegative degree")
    count = len(exits) - 1
    shift = max(exits)
    scale = rates * time ** count / factorial(count)
    homogeneous = [F(1)] + [F(0)] * degree
    for value in exits:
        step = (shift - value) * time
        for j in range(1, degree + 1):
            homogeneous[j] += step * homogeneous[j - 1]
    partial = sum(homogeneous[j] * factorial(count) / factorial(count + j)
                  for j in range(degree + 1))
    x = (shift - min(exits)) * time
    lo, hi = exp_minus_bounds(shift * time, degree)
    ratio = x / (degree + 2)
    if ratio >= 1:
        return scale * lo * partial, scale
    tail = x ** (degree + 1) / factorial(degree + 1) / (1 - ratio)
    return scale * lo * partial, min(scale, scale * hi * (partial + tail))


@dataclass(frozen=True)
class Edge:
    parent: int
    child: int
    time: F
    subst: tuple[tuple[F, ...], ...]
    indels: Indels

    def __post_init__(self):
        object.__setattr__(self, "time", F(self.time))
        object.__setattr__(self, "subst", tuple(tuple(map(F, row)) for row in self.subst))


@dataclass
class State:
    words: list[Word]
    paths: list[Path]


class Sampler:
    """Rooted tree with parent indices preceding child indices."""

    def __init__(self, edges, pi, root_ratio, leaves, seed=0, rho=F(1, 2)):
        self.edges = tuple(edges)
        self.pi = pi = tuple(map(F, pi))
        self.root_ratio = root_ratio = F(root_ratio)
        self.leaves = {v: tuple(word) for v, word in leaves.items()}
        self.rng = Random(seed)
        self.rho = rho = F(rho)
        self.n = len(self.edges) + 1
        if not 0 < rho < 1 or not 0 < root_ratio < 1:
            raise ValueError("proposal and root ratios must belong to (0, 1)")
        if not pi or min(pi) <= 0 or sum(pi) != 1:
            raise ValueError("invalid stationary distribution")
        parents = set()
        self.stars = [[] for _ in range(self.n)]
        self.extents = [[] for _ in range(self.n)]
        for index, edge in enumerate(self.edges, 1):
            if edge.child != index or not 0 <= edge.parent < index or edge.time <= 0:
                raise ValueError("edges must be parent-first and have positive times")
            if len(edge.subst) != len(pi) or any(
                len(row) != len(pi) or min(row) <= 0 or sum(row) != 1 for row in edge.subst
            ):
                raise ValueError("expected positive stochastic matrices")
            if any(sum(pi[a] * edge.subst[a][b] for a in range(len(pi))) != pi[b]
                   for b in range(len(pi))):
                raise ValueError("edge matrix must preserve the stationary distribution")
            parents.add(edge.parent)
            self.stars[edge.parent].append(index - 1)
            self.stars[index].append(index - 1)
            self.extents[edge.parent].append(index)
            self.extents[index].append(edge.parent)
        if set(self.leaves) != set(range(self.n)) - parents:
            raise ValueError("one word is required at each leaf")
        if any(a < 0 or a >= len(pi) for word in self.leaves.values() for a in word):
            raise ValueError("letter outside alphabet")
        self.internal = tuple(sorted(parents))

    def initial(self) -> State:
        words = [self.leaves.get(v, ()) for v in range(self.n)]
        paths = [bridge(edge.indels, len(words[edge.parent]), len(words[edge.child]),
                        self.rho, self.rng) for edge in self.edges]
        return State(words, paths)

    def data(self, center, words, paths, size):
        factors = [[F(1)] * len(self.pi) for _ in range(size)]
        outside = F(1)
        trajectories = []
        q = F(1)
        if center == 0:
            outside *= (1 - self.root_ratio) * self.root_ratio ** size
            factors = [list(self.pi) for _ in range(size)]
        for idx, path in zip(self.stars[center], paths, strict=True):
            edge = self.edges[idx]
            incoming = edge.child == center
            left = len(words[edge.parent]) if incoming else size
            right = size if incoming else len(words[edge.child])
            owners, exits, rates = trajectory_data(edge.indels, left, path)
            if len(owners) != right:
                raise ValueError("edge path does not reach its proposed endpoint")
            q *= bridge_mass(edge.indels, left, right, self.rho, path)
            trajectories.append((edge.time, exits, rates))
            if incoming:
                parent = words[edge.parent]
                for j, source in enumerate(owners):
                    values = self.pi if source is None else edge.subst[parent[source]]
                    factors[j] = [a * b for a, b in zip(factors[j], values, strict=True)]
            else:
                child = words[edge.child]
                for letter, source in zip(child, owners, strict=True):
                    if source is None:
                        outside *= self.pi[letter]
                    else:
                        factors[source] = [weight * edge.subst[a][letter]
                                           for a, weight in enumerate(factors[source])]
        for weights in factors:
            outside *= sum(weights)
        return outside, q, trajectories, factors

    def length_components(self, center, words):
        # Half full-support root law, half mixture of neighboring observed lengths.
        return [len(words[v]) for v in self.extents[center]]

    def length_mass(self, n, neighbors):
        return ((1 - self.root_ratio) * self.root_ratio ** n +
                F(neighbors.count(n), len(neighbors))) / 2

    def propose_length(self, neighbors):
        return (self.rng.choice(neighbors) if self.rng.randrange(2) else
                geometric(self.root_ratio, self.rng))

    def star(self, state, center):
        words = state.words
        old_size = len(words[center])
        neighbors = self.length_components(center, words)
        new_size = self.propose_length(neighbors)
        old_paths = [state.paths[idx] for idx in self.stars[center]]
        new_paths = []
        for idx in self.stars[center]:
            edge = self.edges[idx]
            left = new_size if edge.parent == center else len(words[edge.parent])
            right = new_size if edge.child == center else len(words[edge.child])
            new_paths.append(bridge(edge.indels, left, right, self.rho, self.rng))
        old = self.data(center, words, old_paths, old_size)
        new = self.data(center, words, new_paths, new_size)
        accept = self.accept(
            old[0] * new[1] * self.length_mass(new_size, neighbors), old[2],
            new[0] * old[1] * self.length_mass(old_size, neighbors), new[2]
        )
        selected = new if accept else old
        words[center] = tuple(choose(weights, self.rng) for weights in selected[3])
        if accept:
            for idx, path in zip(self.stars[center], new_paths, strict=True):
                state.paths[idx] = path
        return accept

    def accept(self, before, old, after, new):
        bit_prefix, uniform_size, degree = 0, 1, 8
        while True:
            bit_prefix = (bit_prefix << 8) + self.rng.getrandbits(8)
            uniform_size <<= 8
            u_lower = F(bit_prefix, uniform_size)
            u_upper = F(bit_prefix + 1, uniform_size)
            a, b, c, d = before, before, after, after
            for time, exits, rates in old:
                lo, hi = trajectory_bounds(time, exits, rates, degree)
                a, b = a * lo, b * hi
            for time, exits, rates in new:
                lo, hi = trajectory_bounds(time, exits, rates, degree)
                c, d = c * lo, d * hi
            if c >= u_upper * b:
                return True
            if d < u_lower * a:
                return False
            degree *= 2

    def step(self, state):
        if not self.internal:
            return False
        return self.star(state, self.rng.choice(self.internal))

    def homology(self, state):
        """Partition observed residues by their earliest shared vertex and index."""
        labels = [[(0, j) for j in range(len(state.words[0]))]]
        for edge, path in zip(self.edges, state.paths, strict=True):
            owners, _, _ = trajectory_data(edge.indels, len(state.words[edge.parent]), path)
            labels.append([(edge.child, j) if source is None else labels[edge.parent][source]
                           for j, source in enumerate(owners)])
        classes = {}
        for leaf in self.leaves:
            for j, label in enumerate(labels[leaf]):
                classes.setdefault(label, set()).add((leaf, j))
        return {frozenset(column) for column in classes.values()}
