#!/usr/bin/env python3
"""Exact finite iid partition experiments; no Lean execution or CTMC simulation."""
from fractions import Fraction
from functools import reduce
from itertools import product


def multiply(values):
    return reduce(lambda x, y: x * y, values, Fraction(1))


def main():
    pi = (Fraction(1, 4), Fraction(3, 4))
    cases = 0
    for rows in range(1, 5):
        components = min(3, rows)
        assignments = list(product(range(2), repeat=components))
        weights = {state: multiply(pi[a] for a in state) for state in assignments}
        assert sum(weights.values()) == 1
        for component in product(range(components), repeat=rows):
            for column in product((None, 0, 1), repeat=rows):
                support = set(column) - {None}
                bound = multiply(pi[a] for a in support)
                compatible = [state for state in assignments
                              if all(a is None or state[component[i]] == a
                                     for i, a in enumerate(column))]
                mass = sum((weights[state] for state in compatible), Fraction(0))
                observed = {component[i] for i, a in enumerate(column) if a is not None}
                injective = any(len({state[k] for k in observed}) == len(observed)
                                for state in compatible)
                assert 0 <= mass <= bound
                assert (mass == bound) == injective
                for state in compatible:
                    assert mass == multiply(pi[state[k]] for k in observed)
                cases += 1
    print(f"Passed {cases} exact finite partition likelihood, product and equality cases.")


if __name__ == "__main__":
    main()
