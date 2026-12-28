"""Compare a capped marked generator to the scalar flow at positive time."""

from collections import defaultdict
from decimal import Decimal, localcontext


def generator_laws(death, rates, retained, z, time, cap):
    birth_rate = sum(rates.values())
    uniform_rate = (cap + 1) * (death + birth_rate)
    step_rates = {j: rate / uniform_rate for j, rate in rates.items() if j <= retained}
    death_step = death / uniform_rate
    mean = uniform_rate * time

    def propagate(immortal):
        distribution = {(0, False) if immortal else (1, True): Decimal(1)}
        poisson = (-mean).exp()
        result = [Decimal(0), Decimal(0)]
        power = [z ** j for j in range(cap + 2)]
        for step in range(280):
            advanced = defaultdict(Decimal)
            for (n, founder), value in distribution.items():
                nslots = n + immortal
                group = int(founder or immortal)
                result[group] += poisson * value * power[nslots]
                advanced[n, founder] += value * (1 - (n * death + nslots * birth_rate) / uniform_rate)
                for batch, probability in step_rates.items():
                    if nslots and n + batch <= cap:
                        advanced[n + batch, founder] += value * nslots * probability
                if n > founder:
                    advanced[n - 1, founder] += value * (n - founder) * death_step
                if founder:
                    advanced[n - 1, False] += value * death_step
            distribution = advanced
            poisson *= mean / (step + 1)
        return result

    dead, surviving = propagate(False)
    _, immortal = propagate(True)
    return immortal, surviving, dead


def scalar_laws(death, rates, retained, z, time):
    total = sum(rates.values())

    def velocity(flow, _exponent):
        field = sum(rate * flow ** batch for batch, rate in rates.items() if batch <= retained) - total
        return death * (1 - flow) + flow * field, field

    def average_step(value, step):
        a = velocity(*value)
        b = velocity(*(x + step * dx / 2 for x, dx in zip(value, a)))
        c = velocity(*(x + step * dx / 2 for x, dx in zip(value, b)))
        d = velocity(*(x + step * dx for x, dx in zip(value, c)))
        return tuple(x + step * (da + 2 * db + 2 * dc + dd) / 6
                     for x, da, db, dc, dd in zip(value, a, b, c, d))

    steps = 1024
    step = time / steps
    value = z, Decimal(0)
    for _ in range(steps):
        value = average_step(value, step)
    flow, exponent = value
    immortal = z * exponent.exp()
    surviving = immortal * (-death * time).exp()
    return immortal, surviving, flow - surviving


def check():
    with localcontext() as context:
        context.prec = 48
        death = Decimal(".7")
        rates = {1: Decimal(".33"), 3: Decimal(".40"), 4: Decimal(".09")}
        time = Decimal(".25")
        for radius in ("-.44", ".55"):
            z = Decimal(radius)
            for retained in (0, 3, 4):
                generator = generator_laws(death, rates, retained, z, time, cap=80)
                scalar = scalar_laws(death, rates, retained, z, time)
                assert all(abs(left - right) < Decimal("5e-15")
                           for left, right in zip(generator, scalar))


if __name__ == "__main__":
    check()
    print("Capped generator and scalar flow agree for each mark at positive time.")
