"""Exact rational arithmetic for a finite alignment and a population DAG."""
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial, lcm


def rational(x):
    if type(x) not in (Q, int):
        raise ValueError("use integers or Fraction values")
    return Q(x)


def valid_index(i, width):
    return type(i) is int and 0 <= i < width


@dataclass(frozen=True)
class Model:
    """Vertices are numbered upward. The final vertex has no outgoing arcs."""

    parents: tuple
    origin: tuple
    time: tuple
    gamma: tuple
    gaps: tuple
    refresh: Q

    def __post_init__(self):
        v = len(self.parents)
        if len(self.time) != v or len(self.gamma) != v:
            raise ValueError("assign times and gamma for each nonroot vertex")
        if not all(valid_index(i, v + 1) for i in self.origin):
            raise ValueError("invalid sample origin")
        for i, (parents, times) in enumerate(zip(self.parents, self.time)):
            if (len(parents) not in (1, 2) or len(set(parents)) != len(parents)
                    or any(not valid_index(p, v + 1) or p <= i for p in parents)
                    or len(times) != len(parents)):
                raise ValueError("invalid branch or parent list")
        times = tuple(tuple(map(rational, ts)) for ts in self.time)
        gamma, gaps = tuple(map(rational, self.gamma)), tuple(map(rational, self.gaps))
        refresh = rational(self.refresh)
        if (any(t < 0 for ts in times for t in ts) or any(not 0 <= g <= 1 for g in gamma)
                or any(r < 0 for r in gaps) or refresh <= 0):
            raise ValueError("invalid rates, probabilities or times")
        object.__setattr__(self, "parents", tuple(map(tuple, self.parents)))
        object.__setattr__(self, "origin", tuple(self.origin))
        object.__setattr__(self, "time", times)
        object.__setattr__(self, "gamma", gamma)
        object.__setattr__(self, "gaps", gaps)
        object.__setattr__(self, "refresh", refresh)

    def intensity(self, n):
        return Q(n * n) + (n + 1) * self.refresh + n * sum(self.gaps)

    def budget(self, n, m):
        lam = self.intensity(n)
        return sum(((lam * t) ** (m + 1) / factorial(m + 1)
                    for ts in self.time for t in ts), Q())


@dataclass(frozen=True)
class Alignment:
    """Token order is arbitrary. Each sample and site combination occurs at most once."""

    sample: tuple
    pos: tuple
    letters: str

    def __post_init__(self):
        n = len(self.letters)
        if (len(self.pos) != n or len(self.sample) != n
                or not set(self.letters) <= set("ACGT")
                or len(set(zip(self.sample, self.pos))) != n):
            raise ValueError("invalid observations")

    @classmethod
    def from_rows(cls, rows):
        """Use question marks for unobserved cells."""
        if len(set(map(len, rows))) > 1:
            raise ValueError("alignment rows have different lengths")
        cells = [(i, j, a) for i, row in enumerate(rows)
                 for j, a in enumerate(row) if a != "?"]
        return cls(tuple(i for i, _, _ in cells), tuple(j for _, j, _ in cells),
                   "".join(a for _, _, a in cells))

    def __len__(self):
        return len(self.letters)


@dataclass(frozen=True)
class Estimate:
    value: Q
    radius: Q

    @property
    def lower(self):
        return max(Q(), self.value - self.radius)

    @property
    def upper(self):
        return min(Q(1), self.value + self.radius)


def plus_into(dest, src, factor):
    for x, w in src.items():
        dest[x] += factor * w


def normalized(dest, mass):
    return {x: w / mass for x, w in dest.items() if w}


def linear_system(matrix, rhs):
    """Solve and check a square system over the rationals."""
    steps = [row + [a] for row, a in zip(matrix, rhs)]
    n = len(steps)
    for i in range(n):
        j = next(t for t in range(i, n) if steps[t][i])
        steps[i], steps[j] = steps[j], steps[i]
        pivot = steps[i][i]
        steps[i] = [x / pivot for x in steps[i]]
        for j in range(n):
            if j != i and (factor := steps[j][i]):
                steps[j] = [x - factor * y for x, y in zip(steps[j], steps[i])]
    values = [row[-1] for row in steps]
    if any(sum(x * y for x, y in zip(row, values)) != a for row, a in zip(matrix, rhs)):
        raise ArithmeticError("nonzero linear-system residual")
    return values


DONE = ((), 0)


def packed(blocks, pending):
    return (tuple(sorted(blocks)), pending) if pending else DONE


class Engine:
    """A block is a population tag and a bit mask of its descendant tokens."""

    def __init__(self, model, alignment):
        self.net, self.data = model, alignment
        self.n = n = len(alignment)
        self.lam = model.intensity(n)
        sites = [0] * (len(model.gaps) + 1)
        colours = {c: 0 for c in "ACGT"}
        sample_masks = defaultdict(int)
        for i, (s, j, a) in enumerate(zip(alignment.sample, alignment.pos, alignment.letters)):
            if not valid_index(s, len(model.origin)) or not valid_index(j, len(sites)):
                raise ValueError("observation outside the design")
            sample_masks[s] |= 1 << i
            sites[j] |= 1 << i
            colours[a] |= 1 << i
        self.sites = tuple(site for site in sites if site)
        self.cuts = tuple((sum(sites[:j + 1]), rate)
                          for j, rate in enumerate(model.gaps) if rate)
        self.colours = tuple(colours.values())
        self.nondefault = sum(mask for c, mask in colours.items() if c != "A")
        self.initial = packed((((model.origin[s],) * 2, mask)
                               for s, mask in sample_masks.items()), (1 << n) - 1)
        self.scale = lcm((model.refresh / 4).denominator, *(r.denominator for r in model.gaps))
        self.mass = int(self.scale * self.lam)
        self.counts = {}
        self.rows = {}
        self.values = {DONE: Q(1)}

    def row(self, state, tag=None):
        """One proposal, with failed observations omitted. None selects the ancestral population."""
        key = state, tag
        if key in self.rows:
            return self.rows[key]
        blocks, pending = state
        rates = defaultdict(Q)
        rates[state] = self.lam
        here = [(t, bits) for t, bits in blocks if tag is None or t == tag]
        for x, y in combinations(here, 2):
            t, a = x
            u, b = y
            if t == u:
                rest = [block for block in blocks if block != x and block != y]
                rates[state] -= 1
                rates[packed(rest + [(t, a | b)], pending)] += 1
        for t, bits in here:
            for left, r in self.cuts:
                a, b = bits & left, bits & ~left
                if a and b:
                    rest = [block for block in blocks if block != (t, bits)]
                    rates[state] -= r
                    rates[packed(rest + [(t, a), (t, b)], pending)] += r
            for site in self.sites:
                hit = bits & site & pending
                if hit:
                    rates[state] -= self.net.refresh
                    if any(hit & mask == hit for mask in self.colours):
                        rates[packed(blocks, pending ^ hit)] += self.net.refresh / 4
        if not 0 <= rates[state] <= sum(rates.values()) <= self.lam:
            raise ArithmeticError("invalid proposal mass")
        self.rows[key] = normalized(rates, self.lam)
        return self.rows[key]

    def step(self, dist, tag=None):
        result = defaultdict(Q)
        for x, w in dist.items():
            plus_into(result, self.row(x, tag), w)
        return result

    @staticmethod
    def integers(dist):
        d = lcm(*(w.denominator for w in dist.values()))
        return {s: w.numerator * (d // w.denominator) for s, w in dist.items()}, d

    def count_step(self, counts, tag=None):
        result = defaultdict(int)
        for s, weight in counts.items():
            key = s, tag
            if key not in self.counts:
                row = self.row(s, tag)
                if any(self.mass % a.denominator for a in row.values()):
                    raise ArithmeticError("incorrect common denominator")
                self.counts[key] = {x: a.numerator * (self.mass // a.denominator)
                                    for x, a in row.items()}
            for x, y in self.counts[key].items():
                result[x] += weight * y
        return result

    def edge(self, dist, tag, t, m):
        """Poisson conditioning with a common denominator for all partial paths."""
        if not t or not m:
            return dist
        counts, d = self.integers(dist)
        y = rational(t) / self.scale
        w = y.denominator ** m * factorial(m)
        total = w
        result = defaultdict(int, {x: w * z for x, z in counts.items()})
        for j in range(1, m + 1):
            counts = self.count_step(counts, tag)
            w = w // (j * y.denominator) * y.numerator
            total += w * self.mass ** j
            plus_into(result, counts, w)
        return {s: Q(a, d * total) for s, a in result.items() if a}

    def route(self, dist, i):
        result = defaultdict(Q)
        parents = self.net.parents[i]
        g = self.net.gamma[i]
        weights = {parents[0]: Q(1)}
        if len(parents) == 2:
            weights = {parents[0]: g, parents[1]: 1 - g}
        choices = [p for p in weights if weights[p]]
        for (blocks, pending), w in dist.items():
            here = [bits for tag, bits in blocks if tag == (i, i)]
            rest = [b for b in blocks if b[0] != (i, i)]
            for picks in product(choices, repeat=len(here)):
                new, mass = rest.copy(), w
                for p, bits in zip(picks, here):
                    new.append(((i, p), bits))
                    mass *= weights[p]
                result[packed(new, pending)] += mass
        return result

    def enter_root(self, m):
        dist = {self.initial: Q(1)}
        for i, parents in enumerate(self.net.parents):
            dist = self.route(dist, i)
            for p, t in zip(parents, self.net.time[i]):
                dist = self.edge(dist, (i, p), t, m)
                output = defaultdict(Q)
                for (blocks, pending), w in dist.items():
                    new = [((p, p) if tag == (i, p) else tag, bits) for tag, bits in blocks]
                    output[packed(new, pending)] += w
                dist = output
        root = (len(self.net.parents),) * 2
        if any(tag != root for blocks, _ in dist for tag, _ in blocks):
            raise ArithmeticError("tokens outside the root")
        return dist

    def ancestral(self, state):
        """Solve a reachable block of the linear system at fixed pending mask."""
        if state in self.values:
            return self.values[state]
        pending = state[1]
        states = [state]
        indices = {state: 0}
        for s in states:
            for t in self.row(s):
                if t[1] == pending and t not in indices and t not in self.values:
                    indices[t] = len(states)
                    states.append(t)
        n = len(states)
        matrix = [[Q(i == j) for j in range(n)] for i in range(n)]
        rhs = [Q() for _ in states]
        for i, s in enumerate(states):
            for t, w in self.row(s).items():
                if t in indices:
                    matrix[i][indices[t]] -= w
                else:
                    rhs[i] += w * self.ancestral(t)
        values = linear_system(matrix, rhs)
        if any(not 0 <= x <= 1 for x in values):
            raise ArithmeticError("nonprobabilistic root solution")
        self.values.update(zip(states, values))
        return self.values[state]

    def evaluate(self, m, k=None):
        """Use exact ancestral elimination unless a finite root horizon k is supplied."""
        if type(m) is not int or m < 0 or (k is not None and (type(k) is not int or k < 0)):
            raise ValueError("nonnegative integer horizons required")
        dist = self.enter_root(m)
        error = self.net.budget(self.n, m)
        if k is None:
            value = sum((w * self.ancestral(s) for s, w in dist.items()), Q())
        else:
            counts, d = self.integers(dist)
            for _ in range(k):
                counts = self.count_step(counts)
            value = Q(sum(w for (_, mask), w in counts.items() if not mask & self.nondefault),
                      d * self.mass ** k)
            error += self.n * (1 - self.net.refresh / self.lam) ** k
        return Estimate(value, error)
