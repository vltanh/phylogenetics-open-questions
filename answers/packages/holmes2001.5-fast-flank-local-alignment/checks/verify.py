#!/usr/bin/env python3
"""Exact checks for the block PGFs and for the concatenation recurrence."""

from fractions import Fraction as F
from functools import cache
from itertools import product


def block_pgfs(rho, decay, u):
    """Initial immortal contribution, and the contribution of one mortal link."""
    empty = (1 - decay) / (1 - rho * decay)
    tail = rho * empty
    immortal = (1 - tail) / (1 - tail * u)
    mortal = empty + (1 - empty) * u * immortal
    return immortal, mortal


def stationary_pair_formula(rho, decay, u, v):
    denominator = (1 - rho * u) * (1 - rho * v)
    denominator -= rho * decay * (1 - u) * (1 - v)
    return (1 - rho) ** 2 / denominator


def check_pgfs():
    rates = [F(1, 5), F(1, 2), F(3, 5), F(10, 11), F(1000, 1001)]
    decays = [F(0), F(1, 10), F(1, 2), F(4, 5), F(1)]
    arguments = [F(0), F(1, 3), F(1, 2), F(4, 5), F(1)]
    count = 0
    for rho, first, second in product(rates, decays, decays):
        empty = (1 - first) / (1 - rho * first)
        assert (1 - rho) / (1 - rho * empty) == 1 - rho * first
        for u, v in product(arguments, repeat=2):
            h1, g1 = block_pgfs(rho, first, u)
            h2, g2 = block_pgfs(rho, second, v)
            through_ancestor = (1 - rho) * h1 * h2 / (1 - rho * g1 * g2)
            assert through_ancestor == stationary_pair_formula(rho, first * second, u, v)
            count += 1
        independent = (1 + rho) ** -2
        rho_decay = rho * first * second
        expected_difference = rho_decay / ((1 + rho) ** 2 * ((1 + rho) ** 2 - rho_decay))
        assert stationary_pair_formula(rho, first * second, rho, rho) - independent == expected_difference
    return count


def check_lattice():
    """Synthetic normalized HMMs test path aggregation independently of TKF transitions."""
    checked = 0
    for k, options in ((2, ("", "0", "1", "01", "10", "00", "11")), (3, ("", "0", "1"))):
        stop = (F(1, 4), F(1, 2), F(1, 3))
        silent = (F(1, 4), F(1, 4), F(1, 6))
        subsets = tuple(tuple(i for i in range(k) if mask & (1 << i)) for mask in range(1, 1 << k))

        def emission(phase, chars):
            weights = ((1, 2), (3, 1), (2, 5))[phase]
            result = F(1)
            for char in chars:
                result *= F(weights[int(char)], sum(weights))
            return result

        def evaluate(words, phases, forced=None):
            full = tuple(map(len, words))

            @cache
            def visit(j, prefix):
                phase = phases[j]
                if j == len(phases) - 1:
                    total = stop[phase] if prefix == full else F(0)
                elif forced is None or forced[0] != j or forced[1] == prefix:
                    total = stop[phase] * visit(j + 1, prefix)
                else:
                    total = F(0)
                for subset in subsets:
                    if any(prefix[i] == full[i] for i in subset):
                        continue
                    column = tuple(words[i][prefix[i]] for i in subset)
                    successor = tuple(prefix[i] + (i in subset) for i in range(k))
                    weight = (1 - stop[phase] - silent[phase]) * emission(phase, column) / len(subsets)
                    total += weight * visit(j, successor)
                return total / (1 - silent[phase])

            return visit(0, (0,) * k)

        @cache
        def single(zone, words):
            return evaluate(words, (zone,))

        for words in product(options, repeat=k):
            indices = tuple(product(*(range(len(w) + 1) for w in words)))
            a_weights = dict.fromkeys(indices, F(0))
            b_weights = dict.fromkeys(indices, F(0))
            for a, b in product(indices, repeat=2):
                if any(left > right for left, right in zip(a, b)):
                    continue
                prefix = tuple(word[:left] for word, left in zip(words, a))
                core = tuple(word[left:right] for word, left, right in zip(words, a, b))
                suffix = tuple(word[right:] for word, right in zip(words, b))
                weight = single(0, prefix) * single(1, core) * single(2, suffix)
                a_weights[a] += weight
                b_weights[b] += weight
            assert evaluate(words, (0, 1, 2)) == sum(a_weights.values())
            for place in indices:
                assert evaluate(words, (0, 1, 2), (0, place)) == a_weights[place]
                assert evaluate(words, (0, 1, 2), (1, place)) == b_weights[place]
                checked += 2
    return checked


if __name__ == "__main__":
    print(f"{check_pgfs()} rational stationary PGF checks")
    print(f"{check_lattice()} exact connector weight checks")
