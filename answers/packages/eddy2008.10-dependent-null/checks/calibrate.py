"""Certified Forward-score tails for composition- and transition-conditioned nulls."""

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from heapq import heappop, heappush
from itertools import count
import json
from math import factorial, prod
from pathlib import Path


def dot(first, second):
    return sum(x * y for x, y in zip(first, second))


def right(matrix, vector):
    return tuple(dot(row, vector) for row in matrix)


def left(vector, matrix):
    return tuple(dot(vector, column) for column in zip(*matrix))


class Automaton:
    def __init__(self, initial, terminal, matrices):
        self.initial = tuple(Q(value) for value in initial)
        self.terminal = tuple(Q(value) for value in terminal)
        self.matrices = {a: tuple(tuple(Q(value) for value in row) for row in matrix)
                         for a, matrix in matrices.items()}
        d = len(self.initial)
        if not d or len(self.terminal) != d or not self.matrices:
            raise ValueError("Provide initial, terminal and one square matrix per symbol")
        if min(self.initial + self.terminal) < 0:
            raise ValueError("Automaton weights must be nonnegative")
        if any(len(a) != 1 or len(matrix) != d or any(len(row) != d or min(row) < 0 for row in matrix)
               for a, matrix in self.matrices.items()):
            raise ValueError("Each single-letter matrix must have the same dimension and nonnegative weights")

    def forward(self, word):
        weights = self.initial
        for a in word:
            weights = left(weights, self.matrices[a])
        return weights

    def score(self, word):
        return dot(self.forward(word), self.terminal)

    @classmethod
    def read(cls, path):
        data = json.loads(path.read_text(), parse_float=Q)
        return cls(data["initial"], data["terminal"], data["matrices"])


def determinant(source):
    """Integer Bareiss elimination with row swaps."""
    if not source:
        return 1
    rows = [list(row) for row in source]
    sign, previous = 1, 1
    for k in range(len(rows) - 1):
        pivot = next((i for i in range(k, len(rows)) if rows[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            rows[k], rows[pivot] = rows[pivot], rows[k]
            sign = -sign
        current = rows[k][k]
        for i in range(k + 1, len(rows)):
            for j in range(k + 1, len(rows)):
                rows[i][j] = (current * rows[i][j] - rows[i][k] * rows[k][j]) // previous
            rows[i][k] = 0
        previous = current
    return sign * rows[-1][-1]


class WordType:
    """A fixed prefix of length k and multiset of (k+1)-step words."""

    def __init__(self, word, order):
        if order < 0:
            raise ValueError("Order must be nonnegative")
        self.order = min(order, len(word))
        self.prefix = word[:self.order]
        self.end = word[len(word) - self.order:]
        multiplicity = Counter(word[i:i + self.order + 1] for i in range(len(word) - self.order))
        qgrams = tuple(sorted(multiplicity))
        self.edges = tuple((edge[:-1], edge[-1], edge[1:]) for edge in qgrams)
        self.edges_from = defaultdict(list)
        for j, (origin, _, _) in enumerate(self.edges):
            self.edges_from[origin].append(j)
        self.start = (self.prefix, tuple(multiplicity[edge] for edge in qgrams))
        self.cached_count = cache(self.count_paths)
        self.cached_children = cache(self.children)

    def count_paths(self, state):
        current, remaining = state
        if not any(remaining):
            return int(current == self.end)
        out, incoming, between = Counter(), Counter(), Counter()
        active = {current, self.end}
        for edge, used in zip(self.edges, remaining):
            if used:
                origin, _, destination = edge
                out[origin] += used
                incoming[destination] += used
                between[origin, destination] += used
                active.update((origin, destination))
        if any(out[v] - incoming[v] != int(v == current) - int(v == self.end) for v in active):
            return 0
        vertices = sorted(active - {self.end})
        cofactor = [[(out[u] if u == v else 0) - between[u, v] for v in vertices]
                    for u in vertices]
        trees = determinant(cofactor)
        if not trees:
            return 0
        numerator = trees * prod(factorial(out[v] - 1 + int(v == self.end)) for v in active)
        denominator = prod(factorial(n) for n in remaining)
        result, rest = divmod(numerator, denominator)
        if rest:
            raise ArithmeticError("The labeled Euler-trail count must divide exactly")
        return result

    def children(self, state):
        current, remaining = state
        result = []
        for j in self.edges_from.get(current, ()):
            if remaining[j]:
                _, symbol, destination = self.edges[j]
                rest = remaining[:j] + (remaining[j] - 1,) + remaining[j + 1:]
                child = (destination, rest)
                size = self.cached_count(child)
                if size:
                    result.append((symbol, child, size))
        return tuple(result)


class FixedLength:
    """All words of one length, without conditioning on composition or transitions."""

    def __init__(self, length, alphabet):
        self.prefix = ""
        self.start = ("", (length,))
        self.alphabet = tuple(sorted(alphabet))
        self.cached_count = lambda state: len(self.alphabet)**state[1][0]
        self.cached_children = cache(self.children)

    def children(self, state):
        size = state[1][0]
        if size == 0:
            return ()
        child = ("", (size - 1,))
        return tuple((a, child, self.cached_count(child)) for a in self.alphabet)


@dataclass(frozen=True)
class Suffix:
    total: tuple
    lower: tuple
    upper: tuple


class Tables:
    """Length-only envelopes and, on demand, exact type-restricted suffix masses."""

    def __init__(self, partition, machine):
        self.partition = partition
        self.machine = machine
        terminal = machine.terminal
        self.wide = [(terminal, terminal)]
        self.table = {}

    @staticmethod
    def extrema(vectors, extremum):
        return tuple(extremum(column) for column in zip(*vectors))

    def length_bounds(self, size):
        while len(self.wide) <= size:
            lo, hi = self.wide[-1]
            self.wide.append((
                self.extrema((right(m, lo) for m in self.machine.matrices.values()), min),
                self.extrema((right(m, hi) for m in self.machine.matrices.values()), max),
            ))
        return self.wide[size]

    def suffix(self, state):
        """Iterative postorder, so the call stack is independent of word length."""
        terminal = self.machine.terminal
        stack = [state]
        while stack:
            node = stack[-1]
            if node in self.table:
                stack.pop()
                continue
            children = self.partition.cached_children(node)
            pending = next((z for _, z, _ in children if z not in self.table), None)
            if pending is not None:
                stack.append(pending)
                continue
            if not children:
                self.table[node] = Suffix(terminal, terminal, terminal)
                stack.pop()
                continue
            by_letter = [(self.machine.matrices[a], self.table[z]) for a, z, _ in children]
            self.table[node] = Suffix(
                self.extrema((right(matrix, s.total) for matrix, s in by_letter), sum),
                self.extrema((right(matrix, s.lower) for matrix, s in by_letter), min),
                self.extrema((right(matrix, s.upper) for matrix, s in by_letter), max),
            )
            stack.pop()
        return self.table[state]

    def bounds(self, state, row, tight):
        if tight:
            value = self.suffix(state)
            lo, hi = value.lower, value.upper
        else:
            lo, hi = self.length_bounds(sum(state[1]))
        return dot(row, lo), dot(row, hi)


@dataclass(frozen=True)
class Certificate:
    lower: Q
    upper: Q
    evaluated: int
    pending_prefixes: int
    e_value: Q | None


def calibrate(word, order, alternative, null=None, budget=None, tight=False, e_value=False,
              unconditioned=False):
    """An exact finite interval for the inclusive p-value at fixed length or in a type."""
    if budget is not None and budget < 0:
        raise ValueError("The budget must be nonnegative")
    required = set(word)
    if not required <= alternative.matrices.keys() or (null and not required <= null.matrices.keys()):
        raise ValueError("Every symbol in the word must be in the automata")
    if unconditioned and null and alternative.matrices.keys() != null.matrices.keys():
        raise ValueError("Unconditioned null and alternative must have the same alphabet")
    partition = (FixedLength(len(word), alternative.matrices)
                 if unconditioned else WordType(word, order))
    ht = Tables(partition, alternative)
    rt = Tables(partition, null) if null else None
    h0, r0 = alternative.forward(partition.prefix), null.forward(partition.prefix) if null else None
    h_obs, r_obs = alternative.score(word), null.score(word) if null else 1
    if r_obs == 0:
        raise ValueError("The specified null gives the observed word zero mass")
    whole = (dot(r0, rt.suffix(partition.start).total) if null
             else partition.cached_count(partition.start))
    evid = None
    if e_value:
        h_type = dot(h0, ht.suffix(partition.start).total)
        if not h_type:
            raise ValueError("The alternative assigns this type zero mass")
        evid = whole * h_obs / (r_obs * h_type)
    undecided = whole
    passed, evaluated = 0, 0
    serial = count()
    queue = [(-whole, next(serial), partition.start, h0, r0)]
    while queue and (budget is None or evaluated < budget):
        negative_mass, _, state, hf, rf = heappop(queue)
        mass = -negative_mass
        evaluated += 1
        low_h, high_h = ht.bounds(state, hf, tight)
        low_r, high_r = rt.bounds(state, rf, tight) if rt else (1, 1)
        if low_h * r_obs >= h_obs * high_r:
            passed += mass
            undecided -= mass
        elif high_h * r_obs < h_obs * low_r:
            undecided -= mass
        else:
            for symbol, child, size in partition.cached_children(state):
                next_h = left(hf, alternative.matrices[symbol])
                next_r = left(rf, null.matrices[symbol]) if null else None
                child_mass = dot(next_r, rt.suffix(child).total) if rt else size
                if child_mass > 0:
                    heappush(queue, (-child_mass, next(serial), child, next_h, next_r))
    lo, hi = Q(passed) / whole, Q(passed + undecided) / whole
    if evid and 1 / evid < hi:
        hi = 1 / evid
    return Certificate(lo, hi, evaluated, len(queue), evid)


def local_profile(motif, alphabet, start=Q(1, 4), match=Q(9, 10)):
    """A one-core ungapped local query with uniform flanks and soft match emissions."""
    alphabet = tuple(sorted(set(alphabet)))
    start, match = Q(start), Q(match)
    if not 0 <= start <= 1 or not 0 <= match <= 1:
        raise ValueError("Profile start and match probabilities must be in [0, 1]")
    if not motif or len(alphabet) < 2 or not set(motif) <= set(alphabet):
        raise ValueError("The motif must be nonempty and use an alphabet of at least two letters")
    width, k = len(motif) + 1, len(alphabet)
    matrices = {}
    for a in alphabet:
        table = [[0] * width for _ in range(width)]
        table[0][0] = (1 - start) / k
        table[-1][-1] = Q(1, k)
        for i, b in enumerate(motif):
            emit = match if a == b else (1 - match) / (k - 1)
            table[i][i + 1] = start * emit if i == 0 else emit
        matrices[a] = table
    return Automaton([1] + [0] * (width - 1), [1] + [0] * (width - 2) + [1], matrices)


def switching_null(initial, transition, compositions, copy):
    """Latent composition regimes with a regime-dependent previous-letter copy probability."""
    initial = tuple(map(Q, initial))
    transition = tuple(tuple(map(Q, row)) for row in transition)
    compositions = tuple({a: Q(p) for a, p in row.items()} for row in compositions)
    copy = tuple(map(Q, copy))
    d = len(initial)
    alphabet = tuple(sorted(compositions[0])) if compositions else ()
    if (not d or not alphabet or sum(initial) != 1 or min(initial) < 0
            or len(transition) != d or len(compositions) != d or len(copy) != d
            or any(len(row) != d or sum(row) != 1 or min(row) < 0 for row in transition)
            or any(set(row) != set(alphabet) or sum(row.values()) != 1 or min(row.values()) <= 0
                   for row in compositions)
            or any(not 0 <= value < 1 for value in copy)):
        raise ValueError("Use normalized regime distributions and copy probabilities in [0,1)")
    states = tuple((i, previous) for i in range(d) for previous in (None, *alphabet))
    matrices = {}
    for a in alphabet:
        matrix = []
        for i, previous in states:
            if previous is None:
                emission = compositions[i][a]
            else:
                emission = copy[i] * int(a == previous) + (1 - copy[i]) * compositions[i][a]
            matrix.append([emission * transition[i][j] if letter == a else 0
                           for j, letter in states])
        matrices[a] = matrix
    return Automaton([initial[i] if previous is None else 0 for i, previous in states],
                     [1] * len(states), matrices)


def read_null(path):
    data = json.loads(path.read_text(), parse_float=Q)
    if "compositions" in data:
        return switching_null(data["initial"], data["transition"], data["compositions"], data["copy"])
    return Automaton(data["initial"], data["terminal"], data["matrices"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--order", type=int, default=1)
    parser.add_argument("--unconditioned", action="store_true", help="Condition only on length")
    score = parser.add_mutually_exclusive_group(required=True)
    score.add_argument("--motif")
    score.add_argument("--alternative", type=Path)
    parser.add_argument("--alphabet", default="ACGT")
    parser.add_argument("--null", type=Path, help="Explicit null automaton to condition on the observed type")
    parser.add_argument("--budget", type=int)
    parser.add_argument("--tight", action="store_true", help="Precompute type-specific suffix bounds")
    parser.add_argument("--e-value", action="store_true", help="Precompute alternative type mass")
    args = parser.parse_args()
    try:
        if args.motif is not None:
            model = local_profile(args.motif.upper(), args.alphabet.upper())
            word = args.word.upper()
        else:
            model = Automaton.read(args.alternative)
            word = args.word
        null = read_null(args.null) if args.null else None
        result = calibrate(word, args.order, model, null, args.budget, args.tight, args.e_value,
                           unconditioned=args.unconditioned)
    except (OSError, ValueError, KeyError) as error:
        parser.error(str(error))
    print(json.dumps({"p_lower": str(result.lower), "p_upper": str(result.upper),
                      "expanded_prefixes": result.evaluated, "pending_prefixes": result.pending_prefixes,
                      "e_value": str(result.e_value) if result.e_value is not None else None}, indent=2))


if __name__ == "__main__":
    main()
