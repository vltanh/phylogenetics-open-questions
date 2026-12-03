"""Check event weights, proposals, likelihood intervals, and local sampling."""

from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product
from random import Random

from sampler import Edge, Indels, Sampler, after, bridge_mass, trajectory_bounds, trajectory_data


def events(length, cap):
    yield from ((-1, j, k) for k in range(1, length + 1) for j in range(length - k + 1))
    yield from ((1, j, k) for k in range(1, cap + 1) for j in range(length + 1))


def paths(length, count):
    if not count:
        yield ()
    else:
        for first in events(length, 2):
            for rest in paths(after(length, first), count - 1):
                yield (first,) + rest


def decimal_of(q):
    return Decimal(q.numerator) / Decimal(q.denominator)


def exponential_bidiagonal(exits, rate_factors, time):
    # Taylor propagation on the N+1 phase chain. This also allows unequal rates.
    with localcontext() as context:
        context.prec = 90
        time = decimal_of(time)
        exits = [decimal_of(value) * time for value in exits]
        moves = [decimal_of(value) * time for value in rate_factors]
        term = [Decimal(1)] + [Decimal(0)] * len(moves)
        result = term[-1]
        for degree in range(1, 241):
            term = [(-exits[j] * term[j] + (moves[j-1] * term[j-1] if j else 0)) / degree
                    for j in range(len(term))]
            result += term[-1]
        return result


def model_checks(model):
    detailed_balance = 0
    bridge_checks = 0
    for n in range(6):
        for event in events(n, 6):
            sign, j, k = event
            m = after(n, event)
            assert (model.equilibrium_ratio ** n * model.event_rate(n, event) ==
                    model.equilibrium_ratio ** m * model.event_rate(m, (-sign, j, k)))
            detailed_balance += 1
        finite = sum(model.event_rate(n, event) for event in events(n, 7))
        insertion_tail = model.length_weights(n)[0] * (model.extension * model.equilibrium_ratio) ** 7
        assert finite + insertion_tail == model.exit_rate(n)
        for length in range(4):
            for path in paths(n, length):
                prefix = [n]
                for event in path:
                    prefix.append(after(prefix[-1], event))
                q = F(0)
                rho = F(2, 5)
                for k in range(length + 1):
                    z = prefix[k]
                    b = prefix[-1]
                    if z == b:
                        closure_choices = {(): F(1)}
                    else:
                        sign = 1 if z < b else -1
                        closure_choices = {
                            ((sign, j, abs(z-b)),): F(1, min(z,b)+1)
                            for j in range(min(z,b)+1)
                        }
                    weight = (1 - rho) * rho ** k
                    for (start, event) in zip(prefix[:k], path[:k], strict=True):
                        weight *= model.event_rate(start, event) / model.exit_rate(start)
                    q += weight * closure_choices.get(path[k:], 0)
                assert q > 0 and q == bridge_mass(model, n, prefix[-1], rho, path)
                bridge_checks += 1
    return detailed_balance, bridge_checks


def enclosure_checks():
    rng = Random(42)
    for i in range(72):
        count = i % 5
        exits = [F(rng.randint(1, 13), 7) for _ in range(count + 1)]
        if i % 3 == 0:
            exits[-1] = exits[0]
        rates = [exits[j] / 4 for j in range(count)]
        total = F(1)
        for r in rates:
            total *= r
        time = F(rng.randint(1, 11), 17)
        value = exponential_bidiagonal(exits, rates, time)
        previous = (F(0), F(1))
        for degree in (6, 12, 24):
            lo, hi = trajectory_bounds(time, exits, total, degree)
            assert previous[0] <= lo <= hi <= previous[1]
            with localcontext() as context:
                context.prec = 90
                assert decimal_of(lo) < value < decimal_of(hi)
            previous = (lo, hi)
    return 72


def star_likelihood(sampler, state, center, proposed_paths, candidate):
    words = state.words.copy()
    words[center] = candidate
    value = F(1)
    if center == 0:
        value *= (1 - sampler.root_ratio) * sampler.root_ratio ** len(candidate)
        for a in candidate:
            value *= sampler.pi[a]
    for index, path in zip(sampler.stars[center], proposed_paths, strict=True):
        edge = sampler.edges[index]
        owners, _, _ = trajectory_data(edge.indels, len(words[edge.parent]), path)
        for letter, owner in zip(words[edge.child], owners, strict=True):
            value *= (sampler.pi[letter] if owner is None else
                      edge.subst[words[edge.parent][owner]][letter])
    return value


def star_checks():
    pi = (F(1, 2), F(1, 2))
    rate = ((F(15, 16), F(1, 16)), (F(1, 16), F(15, 16)))
    model = Indels(F(1, 4), F(1, 2), F(2, 3), flanks=True)
    edges = [Edge(a, b, F(1, 4), rate, model)
             for a, b in ((0, 1), (0, 2), (1, 3), (1, 4))]
    sampler = Sampler(edges, pi, F(2, 3), {2: (0,), 3: (1,), 4: (1,)}, seed=588)
    state = sampler.initial()
    seen = set()
    accepted = 0
    cases = 0
    for _ in range(60):
        for center in sampler.internal:
            current = len(state.words[center])
            history = [state.paths[idx] for idx in sampler.stars[center]]
            expected = sum(star_likelihood(sampler, state, center, history, word)
                           for word in product(range(len(pi)), repeat=current))
            weight, proposal, _, rows = sampler.data(center, state.words, history, current)
            assert expected == weight and proposal > 0 and len(rows) == current
            accepted += sampler.star(state, center)
            assert all(state.words[v] == word for v, word in sampler.leaves.items())
            homology = sampler.homology(state)
            assert sum(map(len, homology)) == 3
            assert all(len({v for v, _ in cl}) == len(cl) for cl in homology)
            seen.add(frozenset(homology))
            cases += 1
    assert accepted > 0 and len(seen) >= 2
    return cases, accepted, len(seen)


if __name__ == "__main__":
    results = [model_checks(Indels(F(3, 5), F(2, 3), F(5, 7), flanks))
               for flanks in (False, True)]
    for name, count in zip(("detailed balance", "bridge masses"), map(sum, zip(*results)), strict=True):
        print(f"{name}: {count}")
    print(f"trajectory enclosures: {enclosure_checks()}")
    cases, accepted, partitions = star_checks()
    print(f"collapsed local likelihoods: {cases}; accepted proposals: {accepted}; leaf partitions: {partitions}")
