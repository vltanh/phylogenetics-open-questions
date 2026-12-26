"""Exact rational oracles for count priors and blocked CAT reallocation."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import lcm, prod
from random import Random


def rising(x, n):
    return prod(x + j for j in range(n))


def falling(k, h):
    return prod(k - j for j in range(h)) if k >= h else 0


def partitions(items):
    if not items:
        yield ()
        return
    earlier, new = items[:-1], items[-1]
    for part in partitions(earlier):
        for j in range(len(part)):
            yield part[:j] + (part[j] + (new,),) + part[j + 1:]
        yield part + ((new,),)


def canonical(groups):
    return tuple(sorted(tuple(sorted(group)) for group in groups if group))


def restrict(part, subset):
    return canonical(set(block) & subset for block in part)


def weight(part, gamma):
    return prod(rising(gamma, len(block)) for block in part)


def stirling(n, gamma):
    table = [[Q(0)] * (n + 2) for _ in range(n + 1)]
    table[0][0] = Q(1)
    for m in range(n):
        for h in range(1, m + 2):
            table[m + 1][h] = (m + gamma * h) * table[m][h] + gamma * table[m][h - 1]
    return table


def terminal_occupied(n, gamma, laws):
    normalizer = stirling(n, gamma)[n]
    return [Q(0)] + [laws.get(h, Q(0)) / normalizer[h] for h in range(1, n + 1)]


def conditional_capacity(n, h, gamma, law):
    raw = {k: p * falling(k, h) / rising(k * gamma, n) for k, p in law.items()}
    total = sum(raw.values())
    return total, {k: w / total for k, w in raw.items()} if total else {}


def terminal_capacity(n, gamma, law):
    return [conditional_capacity(n, h, gamma, law)[0] for h in range(n + 1)]


def backward(terminal, gamma):
    n = len(terminal) - 1
    table = [[Q(0)] * (n + 2) for _ in range(n + 1)]
    table[n][:-1] = terminal
    for m in range(n - 1, -1, -1):
        for h in range(m + 1):
            table[m][h] = (m + gamma * h) * table[m + 1][h] + gamma * table[m + 1][h + 1]
    return table


def continuations(part, new, gamma, table):
    m, h = sum(map(len, part)), len(part)
    total = table[m][h]
    assert total > 0
    for j, block in enumerate(part):
        flow = (len(block) + gamma) * table[m + 1][h]
        if flow:
            enlarged = part[:j] + (block + (new,),) + part[j + 1:]
            yield canonical(enlarged), flow / total
    flow = gamma * table[m + 1][h + 1]
    if flow:
        yield canonical(part + ((new,),)), flow / total


def completion_law(exterior, added, gamma, table):
    law = {exterior: Q(1)}
    for i in added:
        advanced = defaultdict(Q)
        for part, p in law.items():
            for option, mass in continuations(part, i, gamma, table):
                advanced[option] += p * mass
        law = advanced
    return dict(law)


def completion_draw(exterior, added, gamma, table, rng):
    state = exterior
    for i in added:
        options = list(continuations(state, i, gamma, table))
        den = lcm(*(p.denominator for _, p in options))
        draw = rng.randrange(den)
        for part, p in options:
            draw -= int(p * den)
            if draw < 0:
                state = part
                break
        else:
            raise AssertionError("The conditional probabilities did not sum to one")
    return state


def verify_allocations():
    for gamma in (Q(1, 2), Q(1), Q(3, 2)):
        n = 5
        all_parts = tuple(partitions(tuple(range(n))))
        for cap in range(1, n + 1):
            dense = stirling(n, gamma)[n]
            matrix = [[falling(k, h) * dense[h] / rising(k * gamma, n)
                       for k in range(1, cap + 1)] for h in range(1, cap + 1)]
            assert all(sum(column) == 1 and column[0] > 0 for column in zip(*matrix))
            original = [Q(k, cap * (cap + 1) // 2) for k in range(1, cap + 1)]
            induced = [sum(value * p for value, p in zip(row, original)) for row in matrix]
            inverse = [Q(0)] * cap
            for j in reversed(range(cap)):
                inverse[j] = (induced[j] - sum(
                    matrix[j][k] * inverse[k] for k in range(j + 1, cap))) / matrix[j][j]
            assert inverse == original
        assert [sum(weight(part, gamma) for part in all_parts if len(part) == h)
                for h in range(n + 1)] == stirling(n, gamma)[n][:-1]
        capacity = {1: Q(1, 4), 3: Q(1, 2), 6: Q(1, 4)}
        occupied = {1: Q(2, 5), 4: Q(3, 5)}
        for terminal, target in ((terminal_capacity(n, gamma, capacity), None),
                                 (terminal_occupied(n, gamma, occupied), occupied)):
            prior = {part: terminal[len(part)] * weight(part, gamma)
                     for part in all_parts if terminal[len(part)]}
            assert sum(prior.values()) == 1
            if target:
                assert {h: sum(p for part, p in prior.items() if len(part) == h)
                        for h in target} == target
            table = backward(terminal, gamma)
            assert table[0][0] == 1
            for m in range(n + 1):
                for ex in combinations(range(n), m):
                    outer = set(ex)
                    added = tuple(sorted(set(range(n)) - outer, reverse=True))
                    for exterior in partitions(ex):
                        neighbors = {part: p for part, p in prior.items() if restrict(part, outer) == exterior}
                        if not neighbors:
                            continue
                        normalizer = sum(neighbors.values())
                        assert table[m][len(exterior)] * weight(exterior, gamma) == normalizer
                        direct = {part: p / normalizer for part, p in neighbors.items()}
                        assert completion_law(exterior, added, gamma, table) == direct
                        assert completion_draw(exterior, added, gamma, table, Random(89)) in direct


def normalized_cat_pattern(pi, pattern):
    """Exactly evaluate a two-leaf CAT-Poisson pruning likelihood."""
    z = 1 - sum(p * p for p in pi)
    # Both branch times equal -8 log(q) for their own rational q.
    power = Q(8) / z
    assert power.denominator == 1
    edge_decay = tuple(q ** int(power) for q in (Q(4, 5), Q(7, 8)))
    return sum(
        pi[root] * prod(stay * (root == y) + (1 - stay) * pi[y]
                        for y, stay in zip(pattern, edge_decay))
        for root in range(len(pi))
    )


def verify_posterior_flows():
    # A finite profile base checks detailed balance with exact tree likelihoods.
    profiles = [(Q(1, 3), Q(2, 3)), (Q(1, 2), Q(1, 2)), (Q(2, 3), Q(1, 3))]
    sites = ((0, 1), (0, 0), (1, 1))
    terminal = terminal_occupied(len(sites), Q(2), {1: Q(1, 2), 3: Q(1, 2)})
    states = []
    for part in partitions(tuple(range(len(sites)))):
        prior = terminal[len(part)] * weight(part, Q(2))
        if prior == 0:
            continue
        for slots in product(range(len(profiles)), repeat=len(part)):
            labels = {i: slot for block, slot in zip(part, slots) for i in block}
            local = [normalized_cat_pattern(profiles[labels[i]], pattern)
                     for i, pattern in enumerate(sites)]
            assert all(0 < value <= 1 for value in local)
            states.append((part, labels, prior / len(profiles) ** len(part), local))

    def exterior(state, included):
        part, labels, _, _ = state
        return restrict(part, included), tuple(labels[i] for i in sorted(included))

    checked = 0
    for changed in ({0}, {0, 2}, {0, 1, 2}):
        included = set(range(len(sites))) - changed
        for left, right in product(states, states):
            outside = exterior(left, included)
            if outside != exterior(right, included):
                continue
            exterior_prior = sum(s[2] for s in states if exterior(s, included) == outside)
            old = prod(left[3][i] for i in changed)
            new = prod(right[3][i] for i in changed)
            ratio = prod(right[3]) / prod(left[3])
            assert ratio == new / old
            forward = left[2] * prod(left[3]) * right[2] / exterior_prior * min(1, ratio)
            reverse = right[2] * prod(right[3]) * left[2] / exterior_prior * min(1, 1 / ratio)
            assert forward == reverse
            if left != right:
                checked += 1
    print(f"{checked} rational detailed-balance flows checked with normalized CAT pruning.")


if __name__ == "__main__":
    verify_allocations()
    verify_posterior_flows()
    print("Weighted counts, direct occupancy, finite mixtures, and all complement completions matched enumeration.")
