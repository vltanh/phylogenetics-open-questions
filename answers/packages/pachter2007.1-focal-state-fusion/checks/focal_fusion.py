"""Rational focal-state laws, Markov certificates and independent-view fusion."""

from dataclasses import dataclass
from fractions import Fraction as Q
from heapq import heappop, heappush
from math import prod


def dot(x, y):
    return sum((a * b for a, b in zip(x, y)), Q(0))


def row_times(row, matrix):
    return tuple(dot(row, column) for column in zip(*matrix))


def mat_vec(matrix, column):
    return tuple(dot(row, column) for row in matrix)


def tensor_vectors(a, b):
    return tuple(x * y for x in a for y in b)


def tensor(a, b):
    return tuple(tensor_vectors(x, y) for x in a for y in b)


@dataclass(frozen=True)
class Chain:
    """Entry matrices are indexed by emitted label, current and next auxiliary state."""

    first: tuple
    layers: tuple
    final: tuple

    def __post_init__(self):
        object.__setattr__(self, "first", tuple(map(Q, self.first)))
        object.__setattr__(self, "final", tuple(map(Q, self.final)))
        layers = tuple(tuple(tuple(tuple(map(Q, row)) for row in matrix)
                             for matrix in layer) for layer in self.layers)
        object.__setattr__(self, "layers", layers)
        if not self.layers or not self.layers[0] or not self.first or not self.final:
            raise ValueError("focal laws require nonempty layers and boundaries")
        previous = len(self.first)
        k = len(self.layers[0])
        for layer in self.layers:
            if len(layer) != k or not layer[0] or not layer[0][0]:
                raise ValueError("layer label or auxiliary dimension differs")
            following = len(layer[0][0])
            if any(len(matrix) != previous or any(len(row) != following for row in matrix)
                   for matrix in layer):
                raise ValueError("transfer matrices have incompatible dimensions")
            if any(value < 0 for matrix in layer for row in matrix for value in row):
                raise ValueError("transfer weights must be nonnegative")
            previous = following
        if len(self.final) != previous or min((*self.first, *self.final)) < 0:
            raise ValueError("invalid boundary weights")

    @property
    def labels(self):
        return len(self.layers[0])

    def weight(self, word):
        if len(word) != len(self.layers):
            raise ValueError("word must cover every focal position")
        row = self.first
        for layer, label in zip(self.layers, word):
            row = row_times(row, layer[label])
        return dot(row, self.final)

    def messages(self):
        backward = [None] * (len(self.layers) + 1)
        backward[-1] = self.final
        for i in range(len(self.layers) - 1, -1, -1):
            parts = [mat_vec(matrix, backward[i + 1]) for matrix in self.layers[i]]
            backward[i] = tuple(map(sum, zip(*parts)))
        normal = dot(self.first, backward[0])
        if normal <= 0:
            raise ValueError("focal observation has zero total weight")
        return backward, normal

    def marginals(self):
        backward, normal = self.messages()
        gamma, position = [], []
        prefix = self.first
        for i, layer in enumerate(self.layers):
            by_label = [row_times(prefix, matrix) for matrix in layer]
            position.append(tuple(dot(row, backward[i + 1]) / normal for row in by_label))
            if i + 1 < len(self.layers):
                next_by_label = [mat_vec(m, backward[i + 2]) for m in self.layers[i + 1]]
                gamma.append(tuple(tuple(dot(row, nxt) / normal for nxt in next_by_label)
                                   for row in by_label))
            prefix = tuple(map(sum, zip(*by_label)))
        return tuple(position), tuple(gamma)


def collapse(positions, arcs, start, end, labels):
    """Convert an acyclic labelled pair lattice into focal transfer matrices.

    Vertices are numbered in topological order. An arc (u,v,w,None) emits no
    focal label. An arc with integer label emits one focal label.
    """
    if not 0 <= start < len(positions) or not 0 <= end < len(positions):
        raise ValueError("lattice boundaries must be vertices")
    n = positions[end]
    if (positions[start] != 0 or n < 1 or labels < 1
            or any(not 0 <= position <= n for position in positions)):
        raise ValueError("positions must span a nonempty focal string")
    vertices = [[] for _ in range(n + 1)]
    for vertex, position in enumerate(positions):
        vertices[position].append(vertex)
    index = [{vertex: j for j, vertex in enumerate(layer)} for layer in vertices]
    outgoing = [[] for _ in positions]
    for u, v, weight, label in arcs:
        if (not 0 <= u < v < len(positions) or weight < 0
                or positions[v] - positions[u] != (label is not None)
                or label is not None and not 0 <= label < labels):
            raise ValueError("invalid pair lattice arc")
        outgoing[u].append((v, Q(weight), label))

    layers = []
    final = []
    for i, layer in enumerate(vertices):
        matrices = [[] for _ in range(labels)]
        for start_vertex in layer:
            reach = {start_vertex: Q(1)}
            rows = [[Q(0)] * len(vertices[i + 1]) for _ in range(labels)] if i < n else []
            for u in layer[index[i][start_vertex]:]:
                if u not in reach:
                    continue
                for v, weight, label in outgoing[u]:
                    mass = reach[u] * weight
                    if label is None:
                        reach[v] = reach.get(v, Q(0)) + mass
                    else:
                        rows[label][index[i + 1][v]] += mass
            if i < n:
                for target, row in zip(matrices, rows):
                    target.append(tuple(row))
            else:
                final.append(reach.get(end, Q(0)))
        if i < n:
            layers.append(tuple(tuple(matrix) for matrix in matrices))
    first = tuple(Q(vertex == start) for vertex in vertices[0])
    return Chain(first, tuple(layers), tuple(final))


@dataclass(frozen=True)
class MarkovLaw:
    first: tuple
    transitions: tuple

    def lift(self):
        k = len(self.first)
        start_layer = tuple((tuple(self.first[j] if i == j else Q(0) for j in range(k)),)
                            for i in range(k))
        layers = [start_layer]
        for model in self.transitions:
            layers.append(tuple(tuple(tuple(row[z] if j == z else Q(0) for j in range(k))
                                      for row in model) for z in range(k)))
        return Chain((Q(1),), tuple(layers), (Q(1),) * k)

    def weight(self, word):
        if len(word) != len(self.transitions) + 1:
            raise ValueError("word must cover every focal position")
        return self.first[word[0]] * prod(matrix[a][b]
                                          for matrix, a, b in zip(self.transitions, word, word[1:]))


def markovize(positions, gamma):
    k = len(positions[0])
    transitions = []
    for masses, table in zip(positions, gamma):
        transitions.append(tuple(tuple(Q(value) / mass for value in row) if mass
                                 else tuple(Q(j == 0) for j in range(k))
                                 for mass, row in zip(masses, table)))
    return MarkovLaw(positions[0], tuple(transitions))


class RowSpan:
    def __init__(self):
        self.vectors = {}

    def add(self, row):
        reduced = list(row)
        for j, basis in sorted(self.vectors.items()):
            factor = reduced[j]
            if factor:
                reduced = [value - factor * entry for value, entry in zip(reduced, basis)]
        first = next((i for i, value in enumerate(reduced) if value), None)
        if first is not None:
            scale = reduced[first]
            self.vectors[first] = tuple(value / scale for value in reduced)


def markov_certificate(chain, law=None):
    """Return whether this focal law is first-order Markov, and tested ranks."""
    positions, gamma = chain.marginals()
    if law is None:
        law = markovize(positions, gamma)
    else:
        check_markov_law(law)
    if law.first != positions[0] or len(law.transitions) != len(gamma):
        return False, ()
    backward, _ = chain.messages()
    previous = RowSpan()
    previous.add(chain.first)
    spans = [previous]
    ranks = []
    exact = True
    for i, layer in enumerate(chain.layers):
        new = [RowSpan() for _ in layer]
        previous_vectors = [row for span in spans for row in span.vectors.values()]
        for span, matrix in zip(new, layer):
            for row in previous_vectors:
                span.add(row_times(row, matrix))
        ranks.append(tuple(len(span.vectors) for span in new))
        spans = new
        if i + 1 == len(chain.layers):
            break
        jumps = [mat_vec(matrix, backward[i + 2]) for matrix in chain.layers[i + 1]]
        for span, probabilities in zip(spans, law.transitions[i]):
            for vector in span.vectors.values():
                total = dot(vector, backward[i + 1])
                if any(dot(vector, jump) != p * total for p, jump in zip(probabilities, jumps)):
                    exact = False
    return exact, tuple(ranks)


def check_markov_law(law):
    k = len(law.first)
    rows = [law.first]
    for step in law.transitions:
        if len(step) != k:
            raise ValueError("transition row count differs from its labels")
        rows.extend(step)
    if any(len(row) != k or sum(row) != 1 or min(row) < 0 for row in rows):
        raise ValueError("the focal law must be normalized")


def combine(chains, prior):
    """Fuse conditionally independent sources with one common focal prior."""
    if not chains:
        raise ValueError("at least one pair law required")
    check_markov_law(prior)
    n, k = len(prior.transitions) + 1, len(prior.first)
    first, final = (Q(1),), (Q(1),)
    for chain in chains:
        if len(chain.layers) != n or chain.labels != k:
            raise ValueError("focal dimensions differ")
        position, gamma = chain.marginals()
        if (any(value and not p for value, p in zip(position[0], prior.first))
                or any(value and not p
                       for gamma_i, prior_i in zip(gamma, prior.transitions)
                       for row, p_row in zip(gamma_i, prior_i)
                       for value, p in zip(row, p_row))):
            raise ValueError("pair law uses a zero-prior transition")
        first = tensor_vectors(first, chain.first)
        final = tensor_vectors(final, chain.final)

    layers = []
    correction = len(chains) - 1
    for i in range(n):
        before = (prior.first,) if i == 0 else prior.transitions[i - 1]
        layer = []
        for z in range(k):
            raw = ((Q(1),),)
            for chain in chains:
                raw = tensor(raw, chain.layers[i][z])
            layer.append(tuple(
                tuple(value / Q(probs[z]) ** correction if j == z and probs[z] else Q(0)
                      for j in range(k) for value in row)
                for probs in before for row in raw
            ))
        layers.append(tuple(layer))
    return Chain(first, tuple(layers), final * k)


def best_supported(chain, criterion):
    """Optimize expected state or transition accuracy over positive-posterior words."""
    single, gamma = chain.marginals()
    if criterion not in ("state", "transition"):
        raise ValueError("criterion must be state or transition")
    active = {(None, j): (Q(0), ()) for j, weight in enumerate(chain.first) if weight}
    for i, layer in enumerate(chain.layers):
        following = {}
        for (last, u), (score, prefix) in active.items():
            for z, matrix in enumerate(layer):
                if criterion == "state":
                    gain = single[i][z]
                else:
                    gain = gamma[i - 1][last][z] if i else Q(0)
                candidate = score + gain, (*prefix, z)
                for v, mass in enumerate(matrix[u]):
                    if mass and ((z, v) not in following or candidate > following[z, v]):
                        following[z, v] = candidate
        active = following
    return max(value for (_, v), value in active.items() if chain.final[v])


def markov_map(chain):
    """MAP via local transitions, under the focal Markov hypothesis."""
    law = markovize(*chain.marginals())
    active = [(mass, (z,)) for z, mass in enumerate(law.first)]
    for transition in law.transitions:
        active = [max((mass * transition[a][b], (*prefix, b))
                      for a, (mass, prefix) in enumerate(active))
                  for b in range(len(law.first))]
    return max(active)


def marginal_map(chain):
    """Exact focal MAP using prefix masses as upper bounds, not auxiliary Viterbi."""
    backward, normal = chain.messages()
    queue = [(-normal, (), chain.first)]
    while queue:
        negative_mass, prefix, forward = heappop(queue)
        i = len(prefix)
        if i == len(chain.layers):
            return -negative_mass / normal, prefix
        for label, matrix in enumerate(chain.layers[i]):
            row = row_times(forward, matrix)
            mass = dot(row, backward[i + 1])
            if mass:
                heappush(queue, (-mass, (*prefix, label), row))
    raise AssertionError("positive normalizer must yield a complete focal word")


def fuse_markov(laws, prior):
    """Prior-corrected fusion using no auxiliary tensor for Markov focal laws."""
    if not laws:
        raise ValueError("at least one pair law required")
    check_markov_law(prior)
    n, k = len(prior.transitions) + 1, len(prior.first)
    for law in laws:
        check_markov_law(law)
        if len(law.first) != k or len(law.transitions) != n - 1:
            raise ValueError("focal dimensions differ")
        active = {i for i, p in enumerate(law.first) if p}
        if any(not prior.first[i] for i in active):
            raise ValueError("pair law uses a zero-prior initial label")
        for layer, prior_i in zip(law.transitions, prior.transitions):
            following = set()
            for i in active:
                for j, p in enumerate(layer[i]):
                    if p:
                        if not prior_i[i][j]:
                            raise ValueError("pair law uses a zero-prior transition")
                        following.add(j)
            active = following

    def corrected(values, p):
        return prod(values, start=Q(1)) / Q(p) ** (len(laws) - 1) if p else Q(0)

    first = tuple(corrected((law.first[j] for law in laws), p)
                  for j, p in enumerate(prior.first))
    transitions = tuple(tuple(
        tuple(corrected((law.transitions[t][i][j] for law in laws), p)
              for j, p in enumerate(row))
        for i, row in enumerate(prior_i)
    ) for t, prior_i in enumerate(prior.transitions))
    return MarkovLaw(first, transitions).lift()


def fuse_exact(chains, prior):
    """Use the fast chain only when the supplied pair focal laws certify."""
    chains = tuple(chains)
    laws = []
    for source in chains:
        law = markovize(*source.marginals())
        if not markov_certificate(source, law)[0]:
            return combine(chains, prior), False
        laws.append(law)
    return fuse_markov(laws, prior), True


def linear_marginal_pool(chains, weights):
    """The Markov completion of Eq. 2.20 with constant per-source weights."""
    if len(chains) != len(weights) or not chains or min(weights) < 0 or sum(weights) != 1:
        raise ValueError("use nonnegative weights summing to one")
    if any(chain.labels != chains[0].labels or len(chain.layers) != len(chains[0].layers)
           for chain in chains):
        raise ValueError("focal dimensions differ")
    tables = [chain.marginals() for chain in chains]
    k, n = chains[0].labels, len(chains[0].layers)
    positions = tuple(tuple(sum(w * table[0][i][a] for w, table in zip(weights, tables))
                            for a in range(k)) for i in range(n))
    gamma = tuple(tuple(tuple(sum(w * table[1][i][a][b] for w, table in zip(weights, tables))
                              for b in range(k)) for a in range(k)) for i in range(n - 1))
    return markovize(positions, gamma)
