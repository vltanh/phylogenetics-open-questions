"""Check finite pulse examples by explicit population-history enumeration."""

from decimal import Decimal, localcontext
from itertools import product
from math import exp, inf, isclose
from random import Random
from sys import float_info

from timed import Boundary, PulseModel, draw, estimators, log_density, two_species


def decimal(x):
    return Decimal(str(x))


def direct_density(model, genealogy):
    """Enumerate unaggregated transfer histories for a ranked genealogy."""
    schedule = [(event.time, 0, index) for index, event in enumerate(model.boundaries)]
    schedule += [(time, 1, (left, right)) for time, left, right in genealogy]
    schedule.sort()
    initial = {1 << i: pop for i, pop in enumerate(model.initial)}

    def enumerate_paths(index, epoch, now, assignment):
        if len(assignment) == 1:
            return Decimal(1)
        time, kind, event = schedule[index]
        rates = model.rates[epoch]
        locations = tuple(assignment.values())
        hazards = sum(decimal(rates[left]) for i, left in enumerate(locations)
                      for right in locations[:i] if left == right)
        survival = (-(decimal(time) - decimal(now)) * hazards).exp()
        if kind == 1:
            left, right = event
            if assignment[left] != assignment[right]:
                return Decimal(0)
            next_states = dict(assignment)
            population = next_states.pop(left)
            next_states.pop(right)
            next_states[left | right] = population
            return survival * decimal(rates[population]) * enumerate_paths(
                index + 1, epoch, time, next_states
            )

        boundary = model.boundaries[event]
        total = Decimal(0)
        for destinations in product(*(boundary.destinations[location] for location in locations)):
            move_probability = Decimal(1)
            next_states = {}
            for label, (population, probability) in zip(assignment, destinations, strict=True):
                next_states[label] = population
                move_probability *= decimal(probability)
            if move_probability > 0:
                total += move_probability * enumerate_paths(index + 1, epoch + 1, time, next_states)
        return survival * total

    with localcontext() as ctx:
        ctx.prec = 55
        return enumerate_paths(0, 0, 0, initial)


def check_history_enumeration():
    model = PulseModel(
        (0, 0, 1, 1),
        ((1, 3), (2, 5), (1, 4), (3, 2), (1.5,)),
        (
            Boundary(0, (((0, 1),), ((1, 1),))),
            Boundary(1, (((0, .5), (1, .5)), ((0, .25), (1, .75)))),
            Boundary(1, (((0, .125), (1, .875)), ((1, 1),))),
            Boundary(2, (((0, 1),), ((0, 1),))),
        ),
    )
    for times in ((.2, .4, .7), (.2, 1.5, 2.5), (.5, .6, 2.5), (2.1, 2.2, 2.3)):
        for pairings in (((1, 2), (4, 8), (3, 12)), ((1, 4), (2, 8), (5, 10)),
                         ((1, 4), (2, 5), (7, 8))):
            genealogy = tuple((time, a, b) for time, (a, b) in zip(times, pairings, strict=True))
            expected = direct_density(model, genealogy)
            actual = log_density(model, genealogy)
            if expected == 0:
                assert actual == -inf
            else:
                assert isclose(exp(actual), float(expected), rel_tol=2e-14)


def check_numerical_model():
    rounded = PulseModel((0, 0), ((2,), (2,)),
                         (Boundary(0, (((0, .4), (0, .5999999999)),)),))
    expected = 2 * exp(-2)
    assert isclose(exp(log_density(rounded, ((1, 1, 2),))), expected, rel_tol=1e-14)
    h, j = estimators(0.0, -1e-12)
    assert isclose(h, 1e-24 / 8, rel_tol=1e-12)
    assert isclose(j, 1e-24 / 8, rel_tol=1e-12)
    for model, test in (
        (two_species(1e20, 1), lambda model: draw(model, Random(31))),
        (PulseModel((0, 0), ((float_info.max,),)),
         lambda model: log_density(model, ((10, 1, 2),))),
    ):
        try:
            test(model)
        except ArithmeticError:
            pass
        else:
            raise AssertionError("Unrepresentable event arithmetic must signal a numerical error")


if __name__ == "__main__":
    check_history_enumeration()
    check_numerical_model()
    print("Independent abstract history, small-divergence and numerical-range checks passed.")
