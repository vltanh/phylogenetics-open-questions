"""Exact finite recursions on acyclic gapped profile graphs."""

from dataclasses import dataclass
from fractions import Fraction
from math import lcm


@dataclass(frozen=True)
class Arc:
    destination: int
    symbol: int | None
    probability: Fraction


def dyadic_log_floor(value, q):
    """Return floor(q log2(value)) using rational comparisons."""
    value = value**q
    k = value.numerator.bit_length() - value.denominator.bit_length()
    return k - 1 if Fraction(2) ** k > value else k


def dyadic_log_ceil(value, q):
    exponent = dyadic_log_floor(value, q)
    return exponent + (Fraction(2) ** exponent < value**q)


def null_weight(arc, background):
    return Fraction(1) if arc.symbol is None else background[arc.symbol]


def score_weights(graph, background, q, higher=False):
    rounding = dyadic_log_ceil if higher else dyadic_log_floor
    return [
        [rounding(arc.probability / null_weight(arc, background), q) for arc in row]
        for row in graph
    ]


def length_word_weights(graph, length, word=None):
    """Forward mass and best path mass, optionally restricted to a given word."""
    total = [{} for _ in graph]
    best = [{} for _ in graph]
    total[0][0] = best[0][0] = Fraction(1)
    for source, row in enumerate(graph):
        for emitted, probability in total[source].items():
            for arc in row:
                emitting = arc.symbol is not None
                endpoint = emitted + emitting
                if endpoint > length or (word is not None and emitting and
                                         arc.symbol != word[emitted]):
                    continue
                dst = arc.destination
                total[dst][endpoint] = total[dst].get(endpoint, Fraction(0)) + (
                    probability * arc.probability
                )
                best[dst][endpoint] = max(
                    best[dst].get(endpoint, Fraction(0)),
                    best[source][emitted] * arc.probability,
                )
    return total[-1].get(length, Fraction(0)), best[-1].get(length, Fraction(0))


class AcceptedPaths:
    """Exact weighted path incidences in a score-threshold DAG.

    Graph vertices occur in topological order, from 0 to the final vertex.
    Parallel arcs are distinct. The integer score table follows the arc order.
    """

    def __init__(self, graph, length, background, scores, threshold):
        self.graph = graph
        self.length = length
        self.background = background
        self.scores = scores
        self.threshold = threshold
        self.start = (0, 0, 0)
        self.states = [set() for _ in graph]
        self.states[0].add(self.start)
        for level in self.states:
            for state in level:
                for child, _ in self.transitions(state):
                    self.states[child[0]].add(child)
        self.mass = self.backward(None)

    def transitions(self, state):
        v, t, score = state
        for arc, increment in zip(self.graph[v], self.scores[v]):
            consumed = t + (arc.symbol is not None)
            if consumed <= self.length:
                yield (arc.destination, consumed, score + increment), arc

    def backward(self, fixed_word):
        mass = {}
        for level in reversed(self.states):
            for state in level:
                v, t, k = state
                if v == len(self.graph) - 1:
                    mass[state] = int(t == self.length and k >= self.threshold)
                    continue
                result = 0
                for child, arc in self.transitions(state):
                    if fixed_word is None:
                        result += null_weight(arc, self.background) * mass[child]
                    elif arc.symbol is None or fixed_word[t] == arc.symbol:
                        result += mass[child]
                mass[state] = result
        return mass

    @property
    def incidences(self):
        return self.mass[self.start]

    def multiplicity(self, word):
        return self.backward(word)[self.start]

    def sample(self, rng):
        """Draw the observed word from the exact incidence-weighted law."""
        if not self.incidences:
            raise ValueError("The accepting graph has zero mass")
        state = self.start
        word = []
        while state[0] != len(self.graph) - 1:
            options = []
            for child, arc in self.transitions(state):
                weight = null_weight(arc, self.background) * self.mass[child]
                if weight:
                    options.append((child, arc, weight))
            denominator = lcm(*(weight.denominator for _, _, weight in options))
            integer_weights = [int(weight * denominator) for _, _, weight in options]
            choice = rng.randrange(sum(integer_weights))
            for (child, arc, _), integer_weight in zip(options, integer_weights):
                if choice < integer_weight:
                    state = child
                    if arc.symbol is not None:
                        word.append(arc.symbol)
                    break
                choice -= integer_weight
        return tuple(word)


    def sample_then_test(self, rng, is_exact_hit):
        """One exact-tail trial from an upward-rounded score graph."""
        word = self.sample(rng)
        if is_exact_hit(word) and rng.randrange(self.multiplicity(word)) == 0:
            return word
        return None
