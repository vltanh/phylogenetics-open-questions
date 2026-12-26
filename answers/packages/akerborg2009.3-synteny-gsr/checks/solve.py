"""Local gene-order kernels and a marked finite reconciliation circuit."""

from dataclasses import dataclass
from itertools import permutations, product
from math import exp, expm1, log, log1p


def birth_death_segment(birth, death, elapsed, end_extinction):
    """Return (extinction, log p11, probability of retaining the CTMC kernel)."""
    if birth < 0 or death < 0 or elapsed < 0 or not 0 <= end_extinction <= 1:
        raise ValueError("invalid birth–death segment")
    if elapsed == 0:
        return end_extinction, 0.0, 1.0

    growth = birth - death
    scaled = growth * elapsed
    if birth == 0 or end_extinction == 1:
        log_denom = 0.0
    else:
        if growth == 0 or scaled == 0:
            log_integral = log(elapsed)
        elif scaled > 32:
            log_integral = scaled + log1p(-exp(-scaled)) - log(growth)
        else:
            log_integral = log(abs(expm1(scaled))) - log(abs(growth))
        term = log(birth) + log1p(-end_extinction) + log_integral
        log_denom = max(0.0, term) + log1p(exp(-abs(term)))

    extinction = 1.0
    if end_extinction < 1:
        log_survival = min(0.0, log1p(-end_extinction) + scaled - log_denom)
        extinction = -expm1(log_survival)
    log_p11 = scaled - 2 * log_denom
    retain = exp(min(0.0, log_denom - birth * elapsed))
    return extinction, log_p11, retain


def inversion_generator(size, rate):
    """Signed-order states and generator for equally rated interval inversions."""
    if size < 1 or rate < 0:
        raise ValueError("invalid inversion model")
    states = tuple(tuple(symbol * sign for symbol, sign in zip(word, signs))
                   for word in permutations(range(1, size + 1))
                   for signs in product((-1, 1), repeat=size))
    index = {word: i for i, word in enumerate(states)}
    generator = []
    for word in states:
        row = [0] * len(states)
        for start in range(size):
            for stop in range(start + 1, size + 1):
                turned = tuple(-x for x in reversed(word[start:stop]))
                neighbor = word[:start] + turned + word[stop:]
                row[index[neighbor]] += rate
        row[index[word]] -= sum(row)
        generator.append(tuple(row))
    return states, tuple(generator)


def marked_kernel(inversion, stationary, retain):
    """Transform an inversion CTMC matrix by the hidden-duplication correction."""
    return tuple(tuple(retain * value + (1 - retain) * background
                       for value, background in zip(row, stationary, strict=True))
                 for row in inversion)


@dataclass(frozen=True)
class Placement:
    event: str
    weight: object
    child_starts: tuple = ()


@dataclass(frozen=True)
class Transfer:
    scalar: object
    kernel: tuple


def _dot(values, weights):
    return sum(a * b for a, b in zip(values, weights, strict=True))


def likelihood(*, root, postorder, children, placements, transfers, start, stationary,
               emissions, root_prior=None):
    """Compute the time-grid likelihood on a fixed gene tree.

    A transfer key (gene node, incoming location, event location) has the GSR
    p11, loss and rate weights, and a row-stochastic mark kernel. A placement
    key (gene node, event location) has the event weight and the two child
    start keys, including speciation-side constraints if used. postorder
    lists every child before its parent. All constraints from the GSR grid
    are encoded by the supplied transfer and placement keys.
    """
    table = {}
    transfers_by_node = {}
    placements_by_node = {}
    for (node, incoming, event_location), transfer in transfers.items():
        transfers_by_node.setdefault(node, []).append((incoming, event_location, transfer))
    for (node, event_location), placement in placements.items():
        placements_by_node.setdefault(node, []).append((event_location, placement))
    size = len(stationary)
    for node in postorder:
        at_event = {}
        for event_location, placement in placements_by_node.get(node, ()):
            if placement.event == "leaf":
                values = emissions[node]
            else:
                left, right = (table.get((child, loc), [0] * size)
                               for child, loc in zip(children[node], placement.child_starts,
                                                     strict=True))
                if placement.event == "speciation":
                    values = [a * b for a, b in zip(left, right, strict=True)]
                elif placement.event == "duplication":
                    avg_left = _dot(left, stationary)
                    avg_right = _dot(right, stationary)
                    values = [(a * avg_right + b * avg_left) / 2
                              for a, b in zip(left, right, strict=True)]
                else:
                    raise ValueError(f"unknown placement type {placement.event!r}")
            at_event[event_location] = [placement.weight * value for value in values]

        for incoming, event_location, transfer in transfers_by_node.get(node, ()):
            if event_location not in at_event:
                raise ValueError("transfer references an absent placement")
            combined = table.setdefault((node, incoming), [0] * size)
            for a, row in enumerate(transfer.kernel):
                combined[a] += transfer.scalar * _dot(row, at_event[event_location])

    if root_prior is None:
        root_prior = stationary
    return _dot(table.get((root, start), [0] * size), root_prior)
