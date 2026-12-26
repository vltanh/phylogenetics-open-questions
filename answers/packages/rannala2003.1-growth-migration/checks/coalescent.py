"""A reference Bayesian sampler for a fixed species topology under growth and migration."""

from dataclasses import dataclass, replace
import math

SHAPE = 2.
RATE = 2.
GAP = (0.2, 1.8)
GROWTH = (-0.8, 0.8)


@dataclass(frozen=True)
class Tree:
    """Number leaves first, then binary internal nodes in postorder."""

    leaves: int
    children: tuple
    bands: tuple

    def __post_init__(self):
        if self.leaves < 2 or len(self.children) != self.leaves - 1:
            raise ValueError("supply a rooted binary topology with at least two leaves")
        parents = [-1] * self.size
        for parent, pair in enumerate(self.children, self.leaves):
            left, right = pair
            for child in (left, right):
                if not 0 <= child < parent or parents[child] != -1:
                    raise ValueError("each child must occur once and precede its parent")
                parents[child] = parent
        if any(p == -1 for p in parents[:-1]):
            raise ValueError("the topology must be connected")
        if (len(set(self.bands)) != len(self.bands) or
                any(a == b or not 0 <= a < self.size - 1 or not 0 <= b < self.size - 1
                    for a, b in self.bands)):
            raise ValueError("migration bands must join distinct nonroot branches")
        object.__setattr__(self, "parents", tuple(parents))
        object.__setattr__(self, "band_index", {band: i for i, band in enumerate(self.bands)})

    @property
    def size(self):
        return self.leaves + len(self.children)

    def ages(self, gaps):
        if len(gaps) != len(self.children) or any(g <= 0 for g in gaps):
            raise ValueError("supply a positive node-age increment at each internal vertex")
        ages = [0.] * self.leaves
        for (left, right), gap in zip(self.children, gaps):
            ages.append(max(ages[left], ages[right]) + gap)
        return tuple(ages)

    def active(self, p, time, ages):
        return ages[p] <= time and (self.parents[p] < 0 or time < ages[self.parents[p]])

    def transit(self, lineages, time, ages):
        for i, p in lineages.items():
            while self.parents[p] >= 0 and ages[self.parents[p]] <= time:
                p = self.parents[p]
            lineages[i] = p


@dataclass(frozen=True)
class Parameters:
    gaps: tuple
    growth: tuple
    inverse_size: tuple
    migration: tuple


@dataclass(frozen=True)
class Move:
    time: float
    lineage: int
    target: int


@dataclass(frozen=True)
class Join:
    time: float
    first: int
    second: int


def prior(tree, rng):
    return Parameters(
        tuple(rng.uniform(*GAP) for _ in tree.children),
        tuple(rng.uniform(*GROWTH) for _ in range(tree.size - 1)) + (0.,),
        tuple(rng.gammavariate(SHAPE, 1. / RATE) for _ in range(tree.size)),
        tuple(rng.gammavariate(SHAPE, 1. / RATE) for _ in tree.bands),
    )


def exponential_integral(growth, age, duration):
    """Integral of exp(growth * (time - branch_birth)) over an interval."""
    if growth == 0.:
        return duration
    return math.exp(growth * age) * math.expm1(growth * duration) / growth


def exp_clock(scale, slope, unit_exp):
    """Waiting time of a rate scale * exp(slope * t) clock."""
    if slope == 0.:
        return unit_exp / scale
    scaled = slope * unit_exp / scale
    if scaled <= -1.:
        return math.inf
    return math.log1p(scaled) / slope


def partition(lineages, size):
    groups = [[] for _ in range(size)]
    for lineage, population in lineages.items():
        groups[population].append(lineage)
    return groups


def draw_history(tree, samples, params, rng):
    """Draw one augmented genealogy from its prior via independent hazard clocks."""
    ages = tree.ages(params.gaps)
    boundaries = iter(sorted(set(ages) - {0.}))
    boundary = next(boundaries, math.inf)
    time = 0.
    active = dict(enumerate(samples))
    next_id = len(samples)
    history = []
    while len(active) > 1:
        groups = partition(active, tree.size)
        candidates = []
        for p, group in enumerate(groups):
            if len(group) >= 2:
                slope = params.growth[p]
                rate = math.comb(len(group), 2) * params.inverse_size[p] * math.exp(slope * (time - ages[p]))
                delay = exp_clock(rate, slope, rng.expovariate(1.))
                candidates.append((delay, 0, p, p))
        for (p, q), rate in zip(tree.bands, params.migration):
            if rate and groups[p] and tree.active(q, time, ages):
                candidates.append((rng.expovariate(rate * len(groups[p])), 1, p, q))
        delay, migrate, p, q = min(candidates, default=(math.inf, 0, 0, 0))
        if time + delay >= boundary:
            if not math.isfinite(boundary):
                raise ValueError("the ancestral phase must permit eventual coalescence")
            time = boundary
            tree.transit(active, time, ages)
            boundary = next(boundaries, math.inf)
            continue
        time += delay
        if migrate:
            name = rng.choice(groups[p])
            history.append(Move(time, name, q))
            active[name] = q
        else:
            first, second = sorted(rng.sample(groups[p], 2))
            history.append(Join(time, first, second))
            del active[first], active[second]
            active[next_id] = p
            next_id += 1
    return tuple(history)


@dataclass
class Statistics:
    coal_counts: list
    coal_exposure: list
    migration_counts: list
    migration_exposure: list
    log_shape: float = 0.


def statistics(tree, samples, params, history):
    """Evaluate sufficient statistics for a labeled path, or reject invalid dates."""
    ages = tree.ages(params.gaps)
    boundaries = iter(sorted(set(ages) - {0.}))
    boundary = next(boundaries, math.inf)
    counts = Statistics([0] * tree.size, [0.] * tree.size,
                        [0] * len(tree.bands), [0.] * len(tree.bands))
    active = dict(enumerate(samples))
    next_id = len(samples)
    time = 0.

    def wait(end):
        groups = partition(active, tree.size)
        for p, group in enumerate(groups):
            if len(group) >= 2:
                counts.coal_exposure[p] += math.comb(len(group), 2) * exponential_integral(
                    params.growth[p], time - ages[p], end - time)
        for i, (p, q) in enumerate(tree.bands):
            if tree.active(q, time, ages):
                counts.migration_exposure[i] += len(groups[p]) * (end - time)

    for event in history:
        if event.time <= time or len(active) < 2:
            return None
        while boundary <= event.time:
            if boundary == event.time:
                return None
            wait(boundary)
            time = boundary
            tree.transit(active, time, ages)
            boundary = next(boundaries, math.inf)
        wait(event.time)
        time = event.time
        if isinstance(event, Move):
            if event.lineage not in active or not tree.active(event.target, time, ages):
                return None
            p = active[event.lineage]
            i = tree.band_index.get((p, event.target))
            if i is None:
                return None
            counts.migration_counts[i] += 1
            active[event.lineage] = event.target
        else:
            p = active.get(event.first)
            if p is None or event.first >= event.second or active.get(event.second) != p:
                return None
            counts.coal_counts[p] += 1
            counts.log_shape += params.growth[p] * (time - ages[p])
            del active[event.first], active[event.second]
            active[next_id] = p
            next_id += 1
    return counts if len(active) == 1 else None


def log_density(stats, params):
    if stats is None:
        return -math.inf

    def block(counts, exposures, scales):
        value = 0.
        for count, exposure, scale in zip(counts, exposures, scales):
            if count and not scale:
                return -math.inf
            if count:
                value += count * math.log(scale)
            value -= scale * exposure
        return value

    return (stats.log_shape
            + block(stats.coal_counts, stats.coal_exposure, params.inverse_size)
            + block(stats.migration_counts, stats.migration_exposure, params.migration))


def rate_gibbs(params, path_stats, rng):
    def draw(counts, times):
        return tuple(rng.gammavariate(SHAPE + sum(c), 1. / (RATE + sum(t)))
                     for c, t in zip(zip(*counts), zip(*times)))

    coalescence = draw([q.coal_counts for q in path_stats], [q.coal_exposure for q in path_stats])
    migration = draw([q.migration_counts for q in path_stats], [q.migration_exposure for q in path_stats])
    return replace(params, inverse_size=coalescence, migration=migration)


def tree_likelihood(tips, data, path):
    """JC69 on the vertical tree, with its time unit set by the mutation rate."""
    nodes = [(0., -1, -1) for _ in range(tips)]
    for event in path:
        if isinstance(event, Join):
            nodes.append((event.time, event.first, event.second))
    log_likelihood = 0.
    for column in data:
        vectors = [tuple(float(i == state) for i in range(4)) for state in column]
        log_scale = 0.
        for time, left, right in nodes[tips:]:
            messages = []
            for child in (left, right):
                correlation = math.exp(-4. * (time - nodes[child][0]) / 3.)
                cache = (1. - correlation) * sum(vectors[child]) / 4.
                messages.append([cache + correlation * value for value in vectors[child]])
            merged = tuple(a * b for a, b in zip(*messages))
            normalization = sum(merged)
            if normalization <= 0.:
                return -math.inf
            vectors.append(tuple(value / normalization for value in merged))
            log_scale += math.log(normalization)
        log_likelihood += log_scale - math.log(4.)
    return log_likelihood


def prior_state(tree, samples, data, rng):
    if not samples or len(samples) != len(data):
        raise ValueError("supply sample labels and columns for each locus")
    for group, sites in zip(samples, data):
        if not group or any(not 0 <= p < tree.leaves for p in group):
            raise ValueError("every sampled lineage must be assigned to an extant population")
        if any(len(column) != len(group) or any(x not in range(4) for x in column) for column in sites):
            raise ValueError("each site must contain one state 0 to 3 per sampled lineage")
    params = prior(tree, rng)
    paths = tuple(draw_history(tree, group, params, rng) for group in samples)
    scores = tuple(tree_likelihood(len(group), sites, path)
                   for group, sites, path in zip(samples, data, paths))
    return params, paths, scores


def replace_entry(values, i, value):
    return values[:i] + (value,) + values[i + 1:]


def accept(delta, rng):
    return rng.expovariate(1.) > -delta


def iterate(tree, samples, data, state, rng, refresh=0.03):
    """A mixture of reversible transitions with the same augmented target."""
    params, paths, likelihoods = state
    draw = rng.random()
    if draw < refresh:
        proposed = prior_state(tree, samples, data, rng)
        return proposed if accept(sum(proposed[2]) - sum(likelihoods), rng) else state

    component = rng.randrange(4)
    if component == 0:
        i = rng.randrange(len(paths))
        path = draw_history(tree, samples[i], params, rng)
        new_score = tree_likelihood(len(samples[i]), data[i], path)
        if accept(new_score - likelihoods[i], rng):
            return params, replace_entry(paths, i, path), replace_entry(likelihoods, i, new_score)
        return state

    path_stats = tuple(statistics(tree, group, params, path) for group, path in zip(samples, paths))
    if component == 1:
        return rate_gibbs(params, path_stats, rng), paths, likelihoods
    if component == 2:
        i = rng.randrange(len(params.growth) - 1)
        changed = replace(params, growth=replace_entry(params.growth, i, rng.uniform(*GROWTH)))
    else:
        i = rng.randrange(len(params.gaps))
        changed = replace(params, gaps=replace_entry(params.gaps, i, rng.uniform(*GAP)))
    old = sum(log_density(q, params) for q in path_stats)
    new = sum(log_density(statistics(tree, group, changed, path), changed)
              for group, path in zip(samples, paths))
    return (changed, paths, likelihoods) if accept(new - old, rng) else state
