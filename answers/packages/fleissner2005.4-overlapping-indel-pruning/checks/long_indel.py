"""Two-flank Long Indel rates and certified fixed leaf-homology pruning."""
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import factorial, prod


MODES = {'full': (True, True), 'left': (True, False),
         'right': (False, True), 'inside': (False, False)}


@dataclass(frozen=True)
class Rates:
    rho: F
    deletion: tuple[F, ...]

    def profile(self, size, left, right):
        if left and right:
            return sum((j-size+1)*value for j, value in enumerate(self.deletion, 1) if j >= size)
        if left or right:
            return sum(self.deletion[size-1:])
        return self.deletion[size-1] if size <= len(self.deletion) else 0

    @property
    def total(self):
        return sum(self.deletion)

    @property
    def excess(self):
        return sum((k-1)*value for k, value in enumerate(self.deletion, 1))

    @property
    def birth(self):
        return sum(self.rho**k * value for k, value in enumerate(self.deletion, 1))

    @property
    def terminal_birth(self):
        return sum(self.rho**k * sum(self.deletion[k-1:]) for k in range(1, len(self.deletion)+1))

    @cache
    def exit(self, n, mode):
        slope = self.total + self.birth
        if mode == 'inside':
            return slope*n + self.birth
        if mode in ('left', 'right'):
            return slope*n + self.terminal_birth
        if n == 0:
            return sum(self.rho**k * self.profile(k, True, True)
                       for k in range(1, len(self.deletion)+1))
        return slope*n + self.excess + 2*self.terminal_birth - self.birth

    @cache
    def jumps(self, n, mode):
        """Raw rate terms. Position indexing starts at zero."""
        left, right = MODES[mode]
        events = []
        for k in range(1, len(self.deletion)+1):
            for position in range(n-k+1):
                rate = self.profile(k, left and position == 0, right and position+k == n)
                if rate:
                    events.append((False, position, k, rate))
            for position in range(n+1):
                rate = self.rho**k * self.profile(k, left and position == 0, right and position == n)
                if rate:
                    events.append((True, position, k, rate))
        return tuple(events)


def annotation_sets(word):
    return frozenset(x for x in word if x)


def words(labels, cap):
    """Words with repeatable anonymous positions and single-use visible marks."""
    for size in range(cap+1):
        for word in product((0,) + tuple(labels), repeat=size):
            if len(annotation_sets(word)) == sum(x != 0 for x in word):
                yield word


def one_tick(rates, mode, cap, labels, start, born, frequency):
    result = defaultdict(F)
    if frequency == 0:
        return {(start, born): F(1)}
    hold = 1 - rates.exit(len(start), mode) / frequency
    if hold:
        result[start, born] += hold
    used = annotation_sets(start) | born
    available = tuple(x for x in labels if x not in used)
    for is_birth, p, size, rate in rates.jumps(len(start), mode):
        if is_birth and len(start)+size <= cap:
            for insertion in words(available, size):
                if len(insertion) == size:
                    result[start[:p]+insertion+start[p:], born | annotation_sets(insertion)] += rate/frequency
        if not is_birth:
            result[start[:p]+start[p+size:], born] += rate/frequency
    return result


def polynomial_kernel(rates, mode, cap, labels, time, ticks, frequency, start):
    """Uniformization polynomial omitting its scalar exp(-frequency*time)."""
    result = defaultdict(F)
    vector = {(start, frozenset()): F(1)}
    coefficient = F(1)
    for j in range(ticks+1):
        for state, weight in vector.items():
            result[state] += coefficient*weight
        if j == ticks:
            break
        output = defaultdict(F)
        for (word, born), value in vector.items():
            for state, mass in one_tick(rates, mode, cap, labels, word, born, frequency).items():
                output[state] += value*mass
        vector = output
        coefficient *= frequency*time/(j+1)
    return result


def add_disjoint(first, second):
    result = defaultdict(F)
    for (u, a), (v, b) in product(first.items(), second.items()):
        if not u & v:
            result[u | v] += a*b
    return result


def gap_polynomial(rates, mode, cap, parent, times, leaves, ticks):
    """Return the retained weight excluding the common scalar exponential."""
    labels = frozenset(x for word in leaves.values() for x in word)
    children = tuple(tuple(i for i, p in enumerate(parent) if p == v) for v in range(len(parent)))
    relevant = {}
    for v in reversed(range(len(parent))):
        relevant[v] = frozenset(leaves[v]) if v in leaves else frozenset().union(
            *(relevant[c] for c in children[v])
        )
    terms = tuple(words(sorted(labels), cap))
    frequency = max(rates.exit(n, mode) for n in range(cap+1))

    @cache
    def likelihood(v, word):
        if not children[v]:
            return {frozenset(): F(1)} if word == leaves[v] else {}
        result = {frozenset(): F(1)}
        for child in children[v]:
            message = defaultdict(F)
            local_labels = relevant[child]
            child_start = tuple(x if x in local_labels else 0 for x in word)
            transition = polynomial_kernel(rates, mode, cap, tuple(sorted(local_labels)),
                                           times[child], ticks, frequency, child_start)
            for (target, edge_born), weight in transition.items():
                for desc_born, mass in likelihood(child, target).items():
                    if not edge_born & desc_born:
                        message[edge_born | desc_born] += weight*mass
            result = add_disjoint(result, message)
        return result

    result = sum(
        (1-rates.rho)*rates.rho**len(word)*likelihood(0, word).get(labels-annotation_sets(word), 0)
        for word in terms
    )
    return result, frequency


def exp_neg_interval(x):
    """Rational outward bounds for exp(-x), x nonnegative."""
    last = max(40, 2*(x//1)+2)
    term, total = F(1), F(1)
    for j in range(1, last+1):
        term *= x/j
        total += term
    first = term*x/(last+1)
    remainder = first / (1-x/(last+2))
    return 1/(total+remainder), 1/total


def flux_tail(rates, mode, cap, total_time):
    flux = sum(
        (1-rates.rho)*rates.rho**n*rate
        for n in range(cap+1)
        for is_birth, _, size, rate in rates.jumps(n, mode)
        if is_birth and n+size > cap
    )
    return rates.rho**(cap+1) + total_time*flux


def gap_interval(rates, mode, cap, parent, times, leaves, ticks):
    retained, frequency = gap_polynomial(rates, mode, cap, parent, times, leaves, ticks)
    lo, hi = exp_neg_interval(frequency*sum(times))
    clock = sum((frequency*t)**(ticks+1) / factorial(ticks+1) for t in times[1:])
    length = flux_tail(rates, mode, cap, sum(times))
    return retained*lo, min(F(1), retained*hi + clock + length)


def split_at_anchors(leaves):
    common = set.intersection(*(set(w) for w in leaves.values()))
    first = next(iter(leaves.values()))
    anchors = tuple(x for x in first if x in common)
    gaps = [dict() for _ in range(len(anchors)+1)]
    for leaf, word in leaves.items():
        position = 0
        for j, anchor in enumerate(anchors):
            end = word.index(anchor, position)
            gaps[j][leaf] = word[position:end]
            position = end+1
        gaps[-1][leaf] = word[position:]
    return anchors, gaps


def alignment_interval(rates, cap, parent, times, leaves, ticks):
    """Indel component only. Multiply by the ordinary observed-column likelihoods."""
    anchors, gaps = split_at_anchors(leaves)
    if not anchors:
        return gap_interval(rates, 'full', cap, parent, times, leaves, ticks)
    modes = ('left',) + ('inside',)*(len(anchors)-1) + ('right',)
    scalar = (rates.rho/(1-rates.rho))**len(anchors)
    stop = (rates.total*len(anchors) + rates.excess)*sum(times)
    lo, hi = exp_neg_interval(stop)
    for mode, gap in zip(modes, gaps):
        a, b = gap_interval(rates, mode, cap, parent, times, gap, ticks)
        lo *= a
        hi *= b
    return scalar*lo, min(F(1), scalar*hi)

def column_factor(parent, leaves, residues, composition, transitions):
    """Standard substitution pruning for each observed leaf homology class."""
    observations = defaultdict(dict)
    for leaf, word in leaves.items():
        if len(word) != len(residues[leaf]):
            raise ValueError("character and homology inputs have different lengths")
        for label, character in zip(word, residues[leaf]):
            observations[label][leaf] = character
    children = tuple(tuple(i for i, p in enumerate(parent) if p == v) for v in range(len(parent)))

    def column(entries):
        @cache
        def given(v, a):
            if v in leaves:
                return int(v not in entries or entries[v] == a)
            return prod(sum(transitions[c][a, b]*given(c, b) for b in composition)
                        for c in children[v])

        return sum(weight*given(0, a) for a, weight in composition.items())

    return prod(column(entries) for entries in observations.values())
