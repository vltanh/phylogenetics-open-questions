"""Exact finite-state expansion for a supplied silent-free fragment token model."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product


def inflate(token, emissions, classes, rho, prefixes, suffixes):
    """Return an edge-emitting machine. A zero-length edge emits no letters.

    token maps (source, destination) to probabilities, with B and E endpoints.
    emissions[x][c] holds the tuple of leaves and the joint letter dictionary.
    classes is the distribution over inherited classes. At singleton states the
    caller may supply identical class emissions, which the theorem can collapse.
    Flank inputs are pairs of a continuation probability and letter distribution.
    """
    machine = defaultdict(list)
    number_tips = len(prefixes)
    assert number_tips == len(suffixes)
    core = ("B",)
    finish = ("end",)

    def connect(source, destination, weight, leaves=(), letter_dist=None):
        if weight:
            machine[source].append((destination, weight, leaves, letter_dist))

    def flank_chain(label, phases, end):
        for i, (more, distribution) in enumerate(phases):
            source = (label, i)
            next_phase = (label, i + 1) if i + 1 < number_tips else end
            connect(source, source, more, (i,), distribution)
            connect(source, next_phase, 1 - more)
        return (label, 0) if number_tips else end

    flank_tail = flank_chain("right", suffixes, finish)
    start = flank_chain("left", prefixes, core)
    for (x, y), probability in token.items():
        sources = [core] if x == "B" else [("emit", x, c) for c in classes]
        complete = 1 if x == "B" else 1 - rho
        for source in sources:
            if y == "E":
                connect(source, flank_tail, complete * probability)
            else:
                for rate_class, mass in classes.items():
                    leaves, distribution = emissions[y][rate_class]
                    connect(source, ("emit", y, rate_class),
                            complete * probability * mass, leaves, distribution)
    for token_state, by_class in emissions.items():
        for rate_class, (leaves, distribution) in by_class.items():
            state = ("emit", token_state, rate_class)
            connect(state, state, rho, leaves, distribution)

    for edges in machine.values():
        assert sum(weight for _, weight, _, _ in edges) == 1
    return machine, start, finish


def inference(machine, start, finish, sequences, posteriors=False):
    limits = tuple(map(len, sequences))
    origin = (0,) * len(sequences)

    def steps(state, offsets):
        for dest, weight, leaves, letters in machine.get(state, ()):
            if any(offsets[i] == limits[i] for i in leaves):
                continue
            if leaves:
                column = tuple(sequences[i][offsets[i]] for i in leaves)
                weight *= letters.get(column, 0)
            if weight:
                advanced = tuple(k + (i in leaves) for i, k in enumerate(offsets))
                yield dest, advanced, weight, leaves

    @lru_cache(maxsize=None)
    def remaining(state, offsets):
        if state == finish:
            return Q(offsets == limits)
        return sum(weight * remaining(dest, advanced)
                   for dest, advanced, weight, _ in steps(state, offsets))

    total = remaining(start, origin)
    if not posteriors or not total:
        return total, {}, {}

    # Every silent edge points forward in this phase order. Lexicographic
    # prefix order increases on every emitting edge.
    phase = {"left": 0, "B": 1, "emit": 2, "right": 3}
    states = sorted(machine, key=lambda state: (phase[state[0]], state[1:]))
    seen = defaultdict(Q, {(start, origin): Q(1)})
    boundaries = defaultdict(Q)
    classes = defaultdict(Q)
    for offsets in product(*(range(end + 1) for end in limits)):
        for state in states:
            forward = seen[state, offsets]
            if not forward:
                continue
            for dest, advanced, weight, leaves in steps(state, offsets):
                seen[dest, advanced] += forward * weight
                joint = forward * weight * remaining(dest, advanced) / total
                if not joint:
                    continue
                if state[0] == "left" and not leaves:
                    leaf = state[1]
                    boundaries["left", leaf, offsets[leaf]] += joint
                if dest[0] == "right" and not leaves:
                    leaf = dest[1]
                    boundaries["right", leaf, offsets[leaf]] += joint
                if dest[0] == "emit":
                    for leaf in leaves:
                        classes[leaf, offsets[leaf], dest[2]] += joint
    return total, dict(boundaries), dict(classes)
