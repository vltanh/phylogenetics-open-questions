"""TKF91 pair-pattern bounds and a coupled exact Metropolis decision."""
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import combinations


@dataclass(frozen=True)
class IndelBranch:
    rho: Fraction
    survival: Fraction
    empty_dead: Fraction

    def __post_init__(self):
        for name in ("rho", "survival", "empty_dead"):
            object.__setattr__(self, name, Fraction(getattr(self, name)))
        if not 0 <= self.rho < 1 or not 0 <= self.survival <= 1 or not 0 <= self.empty_dead <= 1 - self.survival:
            raise ValueError("invalid stationary indel branch probabilities")

    @property
    def growth(self):
        return self.rho * self.empty_dead

    @property
    def dead_nonempty(self):
        return 1 - self.survival - self.empty_dead

    @classmethod
    def rational_half_birth(cls, clock):
        """rho = 1/2, clock = exp((lambda - mu) t), giving rational factors."""
        clock = Fraction(clock)
        if not 0 <= clock <= 1:
            raise ValueError("the branch clock must lie in [0, 1]")
        return cls(Fraction(1, 2), clock ** 2, (1 - clock) / (1 - clock / 2))


def powers(x, largest):
    result = [Fraction(1)]
    for _ in range(largest):
        result.append(result[-1] * x)
    return result


@lru_cache(maxsize=16384)
def block_mass(a, b, branch):
    """Coefficient of z**b in the immortal/survivor tail times a dead families."""
    c = branch.growth
    end = 1 - c
    dead = powers(branch.empty_dead, a)
    geo = powers(c, b)
    signal = end
    choose_a = choose_b = 1
    total = Fraction(0)
    for k in range(min(a, b) + 1):
        total += choose_a * choose_b * dead[a - k] * geo[b - k] * signal
        signal *= branch.dead_nonempty * end
        choose_a = choose_a * (a - k) // (k + 1)
        choose_b = choose_b * (b - k) // (k + 1)
    return total


def pair_mass(n, m, pairs, branch):
    """Unconditional homology-pattern mass, including both observed lengths."""
    if n < 0 or m < 0:
        raise ValueError("sequence lengths must be nonnegative")
    before_i = before_j = -1  # Residue coordinates are zero-based.
    result = (1 - branch.rho) * branch.rho ** n
    for i, j in pairs:
        if not (before_i < i < n and before_j < j < m):
            raise ValueError("homologous pairs must strictly increase in both rows")
        result *= branch.survival * block_mass(i - before_i - 1,
                                               j - before_j - 1, branch)
        before_i, before_j = i, j
    return result * block_mass(n - before_i - 1, m - before_j - 1, branch)


def project_two(structure, row_a, row_b):
    """A structure is a tuple of equivalence classes of (row, position) pairs."""
    pairs = []
    for column in structure:
        sites = dict(column)
        if row_a in sites and row_b in sites:
            pairs.append((sites[row_a], sites[row_b]))
    return tuple(sorted(pairs))


def pattern_caps(structure, sizes, pair_branches, chosen=None):
    """Each returned number is an upper bound on the full-pattern mass."""
    for a, b in pair_branches if chosen is None else chosen:
        yield pair_mass(sizes[a], sizes[b], project_two(structure, a, b),
                        pair_branches[a, b])


def emission_cap(structure, observed, stationary, two_site_probability):
    """Multiply the minimum pair marginal within each homologous column."""
    conditional = Fraction(1)
    for column in structure:
        if len(column) == 1:
            a, i = column[0]
            conditional *= stationary[observed[a][i]]
        else:
            conditional *= min(two_site_probability(a, b, observed[a][i], observed[b][j])
                               for (a, i), (b, j) in combinations(column, 2))
    return conditional


class LazyUniform:
    """An exact uniform draw represented by a refining binary interval."""
    def __init__(self, rng):
        self.rng = rng
        self.numerator = 0
        self.denominator = 1

    def below(self, threshold):
        if threshold <= 0:
            return False
        if threshold >= 1:
            return True
        while True:
            if Fraction(self.numerator + 1, self.denominator) <= threshold:
                return True
            if Fraction(self.numerator, self.denominator) >= threshold:
                return False
            self.numerator = 2 * self.numerator + self.rng.getrandbits(1)
            self.denominator *= 2


def screened_decision(current_mass, forward, reverse, candidate_exact,
                      projected_pattern_masses, below, symbol_bound=Fraction(1)):
    """Return (accept, exact candidate score), with None for an unused likelihood.

    below(p) compares the same pre-drawn uniform variate to any threshold p.
    projected_pattern_masses may be a generator, evaluated only when needed.
    """
    current_mass, forward, reverse, symbol_bound = map(
        Fraction, (current_mass, forward, reverse, symbol_bound)
    )
    if current_mass <= 0 or forward <= 0 or reverse < 0:
        raise ValueError("invalid current mass or proposal probabilities")
    if not 0 <= symbol_bound <= 1:
        raise ValueError("invalid symbol likelihood bound")
    factor = reverse / (forward * current_mass)
    if not below(min(1, factor * symbol_bound)):
        return False, None
    for upper in projected_pattern_masses:
        upper = Fraction(upper)
        if not 0 <= upper <= 1:
            raise ValueError("invalid projected pattern probability bound")
        if not below(min(1, factor * upper * symbol_bound)):
            return False, None
    exact = Fraction(candidate_exact())
    return below(min(1, factor * exact)), exact


def canonical(columns):
    return tuple(sorted(tuple(sorted(c)) for c in columns))


def feasible(structure):
    """Check the order of residue columns using the union of per-row chains."""
    by_row = {}
    seen = set()
    for col, sites in enumerate(structure):
        if not sites or len(dict(sites)) != len(sites):
            return False
        for row, site in sites:
            if (row, site) in seen:
                return False
            seen.add((row, site))
            by_row.setdefault(row, []).append((site, col))
    successors = [set() for _ in structure]
    indegree = [0] * len(structure)
    for sites in by_row.values():
        ordered = [col for _, col in sorted(sites)]
        for a, b in zip(ordered, ordered[1:]):
            if b not in successors[a]:
                successors[a].add(b)
                indegree[b] += 1
    ready = [i for i, k in enumerate(indegree) if not k]
    for i in ready:
        for j in successors[i]:
            indegree[j] -= 1
            if not indegree[j]:
                ready.append(j)
    return len(ready) == len(structure)


def unit_neighbors(structure):
    """Feasible splits of one singleton and inverse merges, with duplicates removed."""
    candidates = set()
    for i, col in enumerate(structure):
        others = structure[:i] + structure[i + 1:]
        if len(col) > 1:
            for j, residue in enumerate(col):
                candidates.add(canonical(others + ((residue,), col[:j] + col[j + 1:])))
        else:
            for j, target in enumerate(others):
                merged = canonical(others[:j] + others[j + 1:] + (target + col,))
                if feasible(merged):
                    candidates.add(merged)
    return sorted(candidates)


def unit_step(current, exact_now, exact_evaluator, pattern_bounder, rng, symbol_bounder=None):
    """A lazy sampled transition on homology structures with an optional symbol cap."""
    if not rng.getrandbits(1):
        return current, exact_now, False
    neighbors = unit_neighbors(current)
    if not neighbors:
        return current, exact_now, False
    proposal = rng.choice(neighbors)
    reverse = unit_neighbors(proposal)
    remaining = LazyUniform(rng)
    bound = Fraction(1) if symbol_bounder is None else symbol_bounder(proposal)
    accept, new = screened_decision(exact_now, Fraction(1, len(neighbors)),
                                    Fraction(1, len(reverse)), lambda: exact_evaluator(proposal),
                                    pattern_bounder(proposal), remaining.below, bound)
    return (proposal, new, True) if accept else (current, exact_now, new is not None)
