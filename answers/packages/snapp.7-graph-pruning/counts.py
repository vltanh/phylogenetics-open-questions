"""Rational bounds for labelled and count observations under a diffusion schedule.

The time unit is shared across epochs. A state stores the requested ones
and zeros, in that order, within each population. All rates, frequencies
and durations are rational. Read decimal strings exactly.
"""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
import json
from math import comb, gcd, lcm, prod
from pathlib import Path


def rational(x):
    if type(x) not in (int, float, str, Q):
        raise ValueError("Use rational numbers.")
    return Q(str(x))


def rate(x):
    q = rational(x)
    if q < 0:
        raise ValueError("Negative rate or time.")
    return q


def probability(x):
    q = rate(x)
    if q > 1:
        raise ValueError("Probability above one.")
    return q


def schedule(model):
    root, samples = model["root"], model["samples"]
    if not samples or not root or not model["epochs"]:
        raise ValueError("Specify samples, epochs and oldest frequencies.")
    if any(type(n) is not int or n < 1 for n in samples.values()):
        raise ValueError("Sample sizes must be positive integers.")
    older = list(root)
    epochs = []
    for row in reversed(model["epochs"]):
        pop = list(row["drift"])
        if not pop:
            raise ValueError("Empty population list.")
        for name in ("mutation", "selection", "pulse"):
            if not set(row.get(name, {})) <= set(pop):
                raise ValueError("Unknown population in " + name)
        jumps = {}
        for a, b, m in row.get("migration", ()):
            if a == b or a not in pop or b not in pop or (a, b) in jumps:
                raise ValueError("Invalid or duplicate move.")
            jumps[a, b] = rate(m)
        pulse = []
        rates = []
        for a in pop:
            w = row.get("pulse", {}).get(a, {a: 1})
            weights = {older.index(b): probability(x) for b, x in w.items() if x != 0}
            if sum(weights.values()) != 1:
                raise ValueError("Pulse weights must sum to one exactly.")
            pulse.append(tuple((j, v) for j, v in weights.items() if v))
            u, v = row.get("mutation", {}).get(a, (0, 0))
            c = rate(row["drift"][a])
            s = rational(row.get("selection", {}).get(a, 0))
            out = tuple((pop.index(y), m) for (x, y), m in jumps.items() if x == a and m)
            rates.append((c, rate(u), rate(v), s, out))
        epochs.append((rate(row["duration"]), tuple(rates), tuple(pulse)))
        older = pop
    if not set(samples) <= set(older):
        raise ValueError("Sample populations must be present at the tips.")
    return tuple(map(probability, root.values())), epochs, older


def support(root, epochs):
    """Possible bits at each population. Bit index 0 means an allele one."""
    possible = [(p > 0, p < 1) for p in root]
    for t, rates, pulse in epochs:
        active = [[any(possible[j][b] for j, _ in row) for b in range(2)] for row in pulse]
        if t:
            for i, (_, u, v, _, _) in enumerate(rates):
                active[i][0] |= u > 0
                active[i][1] |= v > 0
            for _ in range(len(active) - 1):
                for i, (_, _, _, _, edges) in enumerate(rates):
                    for j, _ in edges:
                        for b in range(2):
                            active[i][b] |= active[j][b]
        possible = active
    return possible


def states(size, cap):
    """Weak compositions with unused capacity."""
    if not size:
        yield ()
        return
    for k in range(cap + 1):
        for rest in states(size - 1, cap - k):
            yield (k,) + rest


def change(a, i, delta):
    return a[:i] + (a[i] + delta,) + a[i + 1:]


def transition(a, rates, cap):
    """Exit intensity and nonnegative older terms of the labelled equation."""
    out = defaultdict(Q)
    loss = Q(0)
    for i, (c, u, v, s, edges) in enumerate(rates):
        n = a[2*i] + a[2*i+1]
        loss += c * comb(n, 2) + n * (u + v + abs(s) + sum(m for _, m in edges))
        for b, reset in enumerate((u, v)):
            h = 2*i + b
            k = a[h]
            if not k:
                continue
            smaller = change(a, h, -1)
            out[smaller] += reset*k + c*comb(k, 2)
            for j, m in edges:
                out[change(smaller, 2*j + b, 1)] += m*k
            if s and sum(a) < cap:
                out[change(a, h, 1)] += abs(s)*k
                if (s > 0) == (b == 0):
                    out[change(a, h ^ 1, 1)] += 2*abs(s)*k
    return loss, {j: v for j, v in out.items() if v}


def poisson_order(q, bits):
    """Choose k with 2q <= k+2 and 2 w[k+1] <= 2**(-bits) times the prefix."""
    a, b = q.numerator, q.denominator
    k, total, last = 0, 1, 1
    while 2*a > b*(k+2) or (last*a << (bits+1)) > b*(k+1)*total:
        k += 1
        last *= a
        total = total*b*k + last
    return k


def compact(values, scale):
    g = gcd(scale, *values)
    if g == 1:
        return values, scale
    return [v // g for v in values], scale // g


def evolve(keys, rates, cap, duration, old, den, bits):
    if not duration:
        return old, den, 0
    index = {a: i for i, a in enumerate(keys)}
    generator = [transition(a, rates, cap) for a in keys]
    clock = max(loss for loss, _ in generator)
    if not clock:
        return old, den, 0
    order = poisson_order(clock * duration, bits)
    common = lcm(*(v.denominator for loss, row in generator for v in (loss, *row.values())))
    matrix = []
    for i, (loss, row) in enumerate(generator):
        items = [(index[b], int(v * common)) for b, v in row.items()]
        if loss < clock:
            items.append((i, int((clock-loss)*common)))
        matrix.append(items)
    tick = duration / common
    a, b = tick.numerator, tick.denominator
    scale = 1
    v = old
    q = a * int(clock * common)
    normal = 1
    for j in range(order, 0, -1):
        scale *= b*j
        v = [x*scale + a*sum(w*v[h] for h, w in row) for row, x in zip(matrix, old, strict=True)]
        normal = scale + q*normal
    # Same scale for the truncated exponential and twice the first omitted Taylor term.
    bnext = b*(order+1)
    values, den = compact([x*bnext for x in v], den * (normal*bnext + 2*q**(order+1)))
    return values, den, order


def pulse_table(oldkeys, old, den, pulse, cap):
    """Apply independent routing by moving one bit at a time to older slots."""
    if all(row == ((i, Q(1)),) for i, row in enumerate(pulse)) and len(pulse)*2 == len(oldkeys[0]):
        return oldkeys, old, den
    table = dict(zip(oldkeys, old, strict=True))
    keys = list(states(2*len(pulse), cap))
    d = lcm(*(p.denominator for row in pulse for _, p in row))
    weights = [[(i, int(p*d)) for i, p in row] for row in pulse]
    empty = (0,) * len(oldkeys[0])

    def route(y):
        layer = {empty: 1}
        for h, k in enumerate(y):
            for _ in range(k):
                following = defaultdict(int)
                for z, u in layer.items():
                    for i, w in weights[h//2]:
                        following[change(z, 2*i+h%2, 1)] += w*u
                layer = following
        return sum(v*table[z] for z, v in layer.items())

    values = [route(a) * d**(cap-sum(a)) for a in keys]
    values, den = compact(values, den * d**cap)
    return keys, values, den


def distribution(model, cap, bits=40):
    """Return cellwise lower bounds for count probabilities and total missing mass."""
    root, epochs, tips = schedule(model)
    n = tuple(model["samples"].get(a, 0) for a in tips)
    if type(cap) is not int or cap < sum(n) or type(bits) is not int or bits < 1:
        raise ValueError("Need capacity at least the sample size and a positive bit budget.")
    d = lcm(*(x.denominator for x in root))
    colors = [int(v*d) for x in root for v in (x, 1-x)]
    keys = list(states(len(colors), cap))
    old = [prod(x**k for x, k in zip(colors, a, strict=True))*d**(cap-sum(a)) for a in keys]
    den = d**cap
    orders = []
    for t, rates, pulse in epochs:
        keys, values, den = pulse_table(keys, old, den, pulse, cap)
        old, den, k = evolve(keys, rates, cap, t, values, den, bits)
        orders.append(k)
    final = dict(zip(keys, old, strict=True))
    out = {}
    for k in product(*(range(m+1) for m in n)):
        key = tuple(y for i, r in enumerate(k) for y in (r, n[i]-r))
        out[k] = Q(final[key] * prod(comb(m, r) for m, r in zip(n, k, strict=True)), den)
    defect = 1 - sum(out.values())
    if not 0 <= defect <= 1 or any(p < 0 for p in out.values()):
        raise ArithmeticError("Invalid subprobability table.")
    return out, defect, orders


def evidence(model, observed, polymorphic):
    root, epochs, tips = schedule(model)
    samples = model["samples"]
    n = sum(samples.values())
    if len(observed) != n or any(x not in (0, 1) for x in observed):
        raise ValueError("The sample must be binary and match the sample sizes.")
    if polymorphic and not 0 < sum(observed) < n:
        raise ValueError("The sample must be polymorphic.")
    colors = support(root, epochs)
    start = 0
    red = {}
    for i, m in samples.items():
        red[i] = sum(int(x) for x in observed[start:start+m])
        start += m
    k = tuple(red.get(i, 0) for i in tips)
    ranges = []
    for p, (r, w) in zip(tips, colors, strict=True):
        m = samples.get(p, 0)
        ranges.append(range(0 if w else m, (m if r else 0) + 1))
    possible = {j for j in product(*ranges) if not polymorphic or 0 < sum(j) < n}
    if not possible:
        raise ValueError("The conditioning event has zero probability.")
    mult = prod(comb(m, red[i]) for i, m in samples.items())
    return k, possible, mult


def enclose(model, observed, cap, bits=40, polymorphic=False, counts=False):
    """Use one truncation. Output exact rational endpoints and the truncation log."""
    k, possible, mult = evidence(model, observed, polymorphic)
    scale = 1 if counts else mult
    if k not in possible or len(possible) == 1:
        v = Q(int(k in possible), scale)
        return v, v, {"method": "support"}
    out, d, orders = distribution(model, cap, bits)
    a = sum(out[j] for j in possible)
    total = (a + d)*scale
    if total <= 0:
        raise ArithmeticError("Zero upper mass at a possible event.")
    return out[k]/total, (out[k]+d)/total, {"capacity": cap, "orders_old_to_young": orders}


def relative(model, observed, bits=16, polymorphic=False, counts=False):
    """Width at most 2**(-bits) times the lower endpoint, or an exact zero."""
    if type(bits) is not int or bits < 1:
        raise ValueError("A positive precision is required.")
    n = sum(model["samples"].values())
    _, epochs, _ = schedule(model)
    branching = any(t and any(s for _, _, _, s, _ in rates) for t, rates, _ in epochs)
    cap = n
    work = bits + 4
    while True:
        k, possible, mult = evidence(model, observed, polymorphic)
        if k not in possible or len(possible) == 1:
            return enclose(model, observed, cap, work, polymorphic, counts)
        out, d, orders = distribution(model, cap, work)
        if d*(1 << bits) <= out[k] and out[k]:
            total = (sum(out[j] for j in possible) + d) * (1 if counts else mult)
            log = {"capacity": cap, "orders_old_to_young": orders}
            return out[k]/total, (out[k]+d)/total, log
        if branching and d*(1 << work) > 2*len(epochs):
            cap += max(1, cap//2)
        else:
            work *= 2


def posterior(grid, samples, observed, bits=12, polymorphic=False):
    """Bound the posterior of each schedule in a finite prior.

    The population names in the sample and their order are common. Each entry in observed
    is a binary pattern, possibly with repetitions among independent loci.
    """
    if type(bits) is not int or bits < 1:
        raise ValueError("A positive precision is required.")
    if not grid or not observed:
        raise ValueError("Use a nonempty prior and observed marker list.")
    if any(list(m["samples"].items()) != list(samples.items()) for _, m in grid):
        raise ValueError("Grid schedules must use the same sample order and sizes.")
    multiplicities = defaultdict(int)
    for site in observed:
        multiplicities[tuple(site)] += 1
    b = bits + (4*len(observed)).bit_length()
    low, high = [], []
    for w, m in grid:
        a = z = rate(w)
        if a:
            for site, freq in multiplicities.items():
                l, u, _ = relative(m, site, b, polymorphic)
                a *= l**freq
                z *= u**freq
        low.append(a)
        high.append(z)
    if sum(low) == 0:
        raise ValueError("The observed data have zero prior predictive mass.")
    return [(l/(l+sum(high)-h), h/(h+sum(low)-l)) for l, h in zip(low, high, strict=True)]


def dyadic(x, bits, up):
    """Outward rounding to a dyadic bracket, retaining tiny probabilities."""
    if not x:
        return [0, 0]
    t = max(0, bits+2+x.denominator.bit_length()-x.numerator.bit_length())
    a, r = divmod(x.numerator << t, x.denominator)
    return [a + int(up and r != 0), -t]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("configuration", type=Path)
    parser.add_argument("--bits", type=int, default=12)
    parser.add_argument("--cap", type=int)
    parser.add_argument("--polymorphic", action="store_true")
    parser.add_argument("--counts", action="store_true")
    args = parser.parse_args()
    try:
        data = json.loads(args.configuration.read_text(), parse_float=Q)
        if args.bits < 1:
            raise ValueError("Choose a positive precision.")
        opts = (args.polymorphic, args.counts)
        if args.cap is not None:
            lo, hi, log = enclose(data["model"], data["observed"], args.cap, args.bits, *opts)
        else:
            lo, hi, log = relative(data["model"], data["observed"], args.bits+2, *opts)
        print(json.dumps({**log, "format": "[integer, exponent] means integer * 2^exponent",
                          "lower": dyadic(lo, args.bits+3, False),
                          "upper": dyadic(hi, args.bits+3, True)}, indent=2))
    except (ArithmeticError, ValueError, KeyError, OSError, TypeError) as e:
        parser.error(str(e))


if __name__ == "__main__":
    main()
