"""Exact integration of local all-switch reticulation likelihood factors."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import prod


@dataclass
class Factor:
    """Local likelihoods or a message, indexed in the declared scope order."""

    scope: tuple
    table: dict

    def at(self, point):
        return self.table[tuple(point[var] for var in self.scope)]


def bernoulli_factor(scope, emission, point):
    return sum(
        emission[bits] * prod(point[var] if bit else 1 - point[var]
                              for var, bit in zip(scope, bits, strict=True))
        for bits in product((0, 1), repeat=len(scope))
    )


def tabulate(scope, domains, evaluate):
    return Factor(scope, {
        state: evaluate(dict(zip(scope, state, strict=True)))
        for state in product(*(domains[var] for var in scope))
    })


def eliminate(factors, rules, order):
    """Evaluate at independent quadrature rules using an explicit elimination order.

    Each factor contains conditional likelihoods indexed by binary switchings.
    A rule maps support points to weights. Fraction inputs give exact arithmetic.
    The caller can use any nonnegative moment-matching rules.
    """
    order = tuple(order)
    if len(set(order)) != len(order) or set(order) != set(rules):
        raise ValueError("order must list all rule variables once")
    for rule in rules.values():
        if any(not 0 <= x <= 1 or weight <= 0 for x, weight in rule.items()) or sum(rule.values()) != 1:
            raise ValueError("each rule must have positive weights summing to one on [0,1]")
    factors = list(factors)
    for factor in factors:
        scope = factor.scope
        if len(set(scope)) != len(scope) or not set(scope) <= set(rules):
            raise ValueError("each scope must contain distinct known variables")
        if set(factor.table) != set(product((0, 1), repeat=len(scope))):
            raise ValueError("expected a score for each switch assignment")
    domains = {var: tuple(rule) for var, rule in rules.items()}
    tables = [
        tabulate(factor.scope, domains, lambda point: bernoulli_factor(factor.scope, factor.table, point))
        for factor in factors
    ]
    peak_scope = max((len(factor.scope) for factor in tables), default=0)
    for var in order:
        bucket = [factor for factor in tables if var in factor.scope]
        if not bucket:
            continue
        tables = [factor for factor in tables if var not in factor.scope]
        union = set().union(*(factor.scope for factor in bucket))
        remaining = tuple(other for other in order if other != var and other in union)
        peak_scope = max(peak_scope, len(union))

        def marginal(point):
            return sum(
                weight * prod(factor.at({**point, var: x}) for factor in bucket)
                for x, weight in rules[var].items()
            )

        tables.append(tabulate(remaining, domains, marginal))
    return prod(factor.table[()] for factor in tables), peak_scope


def beta_switch_moment(alpha, beta, ones, zeros):
    """Evaluate the Beta expectation of x**ones * (1-x)**zeros."""
    alpha, beta = Q(alpha), Q(beta)
    if min(alpha, beta) <= 0 or min(ones, zeros) < 0:
        raise ValueError("positive shapes and nonnegative exponents required")
    total = ones + zeros
    return (prod(alpha + k for k in range(ones)) * prod(beta + k for k in range(zeros))
            / prod(alpha + beta + k for k in range(total))) if total else Q(1)
