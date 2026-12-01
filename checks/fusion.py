"""Exact donor conditioning for a fixed, time-ordered finite-state fusion graph."""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, prod


def check_graph(parents):
    if not parents or parents[0]:
        raise ValueError("vertex zero must be the unique root")
    for v, row in enumerate(parents[1:], start=1):
        if len(row) not in (1, 2) or len(set(row)) != len(row) or any(p < 0 or p >= v for p in row):
            raise ValueError("supply one or two distinct earlier parent indices")


def minimum_donors(parents):
    """Branch on the two endpoints of an uncovered pair; repeated pairs count once."""
    pairs = tuple(sorted({tuple(sorted(p)) for p in parents if len(p) == 2}))

    @lru_cache(maxsize=None)
    def solve(remaining):
        if not remaining:
            return ()
        choices = []
        for donor in remaining[0]:
            rest = tuple(pair for pair in remaining if donor not in pair)
            choices.append(tuple(sorted((donor, *solve(rest)))))
        return min(choices, key=lambda choice: (len(choice), choice))

    return solve(pairs)


def calculate(parents, states, probability, emission, donors=None):
    """Probability(v, parental state tuple, x) includes the prior at the root.
    Emission(v,x) supplies leaf or internal observation likelihoods.
    Donors may be supplied explicitly. The default minimizes their number.
    """
    check_graph(parents)
    states = tuple(states)
    if not states or len(set(states)) != len(states):
        raise ValueError("the finite state list must be nonempty and duplicate-free")
    donors = tuple(minimum_donors(parents) if donors is None else donors)
    if len(set(donors)) != len(donors) or not set(donors) <= set(range(len(parents))):
        raise ValueError("supply distinct existing donor node indices")
    fixed_nodes = set(donors)
    keep = [None]
    for row in parents[1:]:
        if len(row) == 1:
            keep.append(row[0])
        elif row[0] in fixed_nodes:
            keep.append(row[1])
        elif row[1] in fixed_nodes:
            keep.append(row[0])
        else:
            raise ValueError("one parent of every fusion must be in the donor set")
    total = 0
    for values in product(states, repeat=len(donors)):
        fixed = dict(zip(donors, values))
        below = [{x: emission(v, x) if v not in fixed or fixed[v] == x else 0
                  for x in states} for v in range(len(parents))]
        for v in reversed(range(1, len(parents))):
            p = keep[v]
            for parent_state in states:
                args = tuple(parent_state if i == p else fixed[i] for i in parents[v])
                message = sum(probability(v, args, x)*below[v][x] for x in states)
                below[p][parent_state] *= message
        total += sum(probability(0, (), x)*below[0][x] for x in states)
    return total


def enumerate_all(parents, states, probability, emission):
    return sum(prod(probability(v, tuple(xs[p] for p in row), xs[v])*emission(v, xs[v])
                    for v, row in enumerate(parents))
               for xs in product(states, repeat=len(parents)))


def founder_kernel(copies, pulse_weight):
    """At ordinary nodes sample copies binomially from the parent's frequency.
    At pulse nodes first mix both frequencies, then sample copies binomially.
    Use uniform prior on root counts 0 through copies.
    """
    if copies < 1:
        raise ValueError("need a positive copy count")
    weights = pulse_weight if isinstance(pulse_weight, dict) else None

    @lru_cache(maxsize=None)
    def probability(v, args, x):
        if not args:
            return Fraction(1, copies+1)
        f = Fraction(args[0], copies)
        if len(args) == 2:
            w = weights[v] if weights is not None else pulse_weight
            if not 0 <= w <= 1:
                raise ValueError("pulse weight must belong to [0,1]")
            f = w*f + (1-w)*Fraction(args[1], copies)
        return comb(copies, x)*f**x*(1-f)**(copies-x)

    return probability


def fit_grid(parents, copies, emission, mesh):
    """Fit known pulse sites and enclose the optimal likelihood for one joint event.
    The certificate uses 0 <= emission <= 1 at each node.
    """
    if mesh < 1:
        raise ValueError("mesh must be positive")
    events = [v for v, row in enumerate(parents) if len(row) == 2]
    states = range(copies+1)
    observed = {(v,x): emission(v,x) for v in range(len(parents)) for x in states}
    if any(value < 0 or value > 1 for value in observed.values()):
        raise ValueError("the likelihood bound requires emissions in [0,1]")
    donors = minimum_donors(parents)
    best = -1
    fit = None
    for indices in product(range(mesh+1), repeat=len(events)):
        weights = {v: Fraction(i, mesh) for v, i in zip(events, indices)}
        value = calculate(parents, states, founder_kernel(copies, weights),
                          lambda v,x: observed[v,x], donors)
        if value > best:
            best, fit = value, weights
    upper = min(1, best + Fraction(copies*len(events), 2*mesh))
    return fit, best, upper


if __name__ == "__main__":
    # Nodes 2 and 3 receive admixture from the same two parental populations.
    graph = [(), (0,), (0, 1), (1, 0)]
    evidence = lambda v, x: int(v < 2 or x == 1)
    print("donors", minimum_donors(graph))
    print("likelihood", calculate(graph, range(3), founder_kernel(2, Fraction(1, 3)), evidence))
    print("grid fit and enclosure", fit_grid(graph, 2, evidence, 8))
