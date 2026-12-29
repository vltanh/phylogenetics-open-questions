"""Small linked blocks under the multispecies coalescent with recombination."""

import argparse
import json
from collections import Counter, defaultdict
from dataclasses import dataclass
from decimal import (
    ROUND_CEILING,
    ROUND_FLOOR,
    Context,
    Decimal,
    Underflow,
    getcontext,
    localcontext,
)
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import ceil, comb, factorial, isfinite, prod
from pathlib import Path


def rational(x):
    if isinstance(x, bool):
        raise TypeError("Expected a rational number")
    return F(str(x))


def check(test, msg):
    if not test:
        raise ValueError(msg)


@dataclass(frozen=True)
class Model:
    mutation: tuple
    c: F
    cuts: tuple

    def __post_init__(self):
        object.__setattr__(
            self,
            "mutation",
            tuple(tuple(map(rational, pair)) for pair in self.mutation),
        )
        object.__setattr__(self, "c", rational(self.c))
        object.__setattr__(self, "cuts", tuple(map(rational, self.cuts)))
        check(
            len(self.mutation) > 0 and len(self.cuts) + 1 == len(self.mutation),
            "Specify a rate for every intervening breakpoint",
        )
        check(
            self.c > 0 and all(x >= 0 for x in self.cuts), "Invalid demographic rates"
        )
        check(
            all(len(r) == 2 and min(r) > 0 for r in self.mutation),
            "Use positive forward and reverse mutation rates",
        )

    @property
    def weights(self):
        return tuple((v / min(u, v), u / min(u, v)) for u, v in self.mutation)

    @property
    def d(self):
        return len(self.mutation)


def state(rows):
    """Canonical multiset of chromosomes carrying at least one observation."""
    return tuple(sorted(a for a in rows if a.strip("-")))


def loads(x, d):
    return tuple(sum(a[i] != "-" for a in x) for i in range(d))


def transitions(x, model):
    """Off-diagonal intensities including rejection at the cemetery state None."""
    w = model.weights
    moves = Counter()
    kinds = Counter(x)
    for a, m in kinds.items():
        rest = list(x)
        rest.remove(a)
        for i, j in enumerate(a):
            if j != "-":
                flip = a[:i] + str(1 - int(j)) + a[i + 1 :]
                moves[state(rest + [flip])] += m * model.mutation[i][int(j)]
        for i, r in enumerate(model.cuts, 1):
            if r and a[:i].strip("-") and a[i:].strip("-"):
                left = a[:i] + "-" * (model.d - i)
                right = "-" * i + a[i:]
                moves[state(rest + [left, right])] += m * r
    for a, b in combinations_with_replacement(kinds, 2):
        pairs = comb(kinds[a], 2) if a == b else kinds[a] * kinds[b]
        if not pairs:
            continue
        rate = model.c * pairs
        alpha = F(1)
        for i, (s, t) in enumerate(zip(a, b)):
            if s != "-" and t != "-":
                if s != t:
                    alpha = F(0)
                    break
                alpha /= w[i][int(s)]
        if alpha < 1:
            moves[None] += rate * (1 - alpha)
        if alpha:
            rest = list(x)
            rest.remove(a)
            rest.remove(b)
            merged = "".join(s if s != "-" else t for s, t in zip(a, b))
            moves[state(rest + [merged])] += rate * alpha
    return moves


def reachable(initial, model, stop=False):
    pending = list(initial)
    rows = {}
    while pending:
        x = pending.pop()
        if x in rows:
            continue
        terminal = stop and max(loads(x, model.d)) <= 1
        rows[x] = {} if terminal else transitions(x, model)
        pending.extend(y for y in rows[x] if y is not None and y not in rows)
    return rows


def solve(matrix, rhs):
    """Exact forward elimination and backward substitution on sparse rational rows."""
    n = len(rhs)
    for k in range(n):
        pivot = matrix[k][k]
        for i in range(k + 1, n):
            scale = matrix[i].pop(k, F(0)) / pivot
            if not scale:
                continue
            rhs[i] -= scale * rhs[k]
            for j, q in matrix[k].items():
                if j != k:
                    matrix[i][j] = matrix[i].get(j, F(0)) - scale * q
    out = [F(0)] * n
    for i in reversed(range(n)):
        out[i] = (
            rhs[i] - sum(q * out[j] for j, q in matrix[i].items() if i != j)
        ) / matrix[i][i]
    return out


@lru_cache(maxsize=64)
def root_values(arrivals, model):
    """Return scaled harmonic values on a closed reachable set. Treat as read-only."""
    rows = reachable(arrivals, model, stop=True)
    groups = defaultdict(list)
    h = {}
    for x, row in rows.items():
        count = loads(x, model.d)
        if not row:
            h[x] = prod(
                (1 / sum(w) for k, w in zip(count, model.weights) if k), start=F(1)
            )
        else:
            groups[count].append(x)
    for count in sorted(groups, key=sum):
        states = groups[count]
        pos = {x: i for i, x in enumerate(states)}
        matrix = []
        rhs = []
        for x in states:
            row = rows[x]
            coef = {pos[x]: sum(row.values())}
            b = F(0)
            for y, rate in row.items():
                if y is None:
                    continue
                if y in pos:
                    coef[pos[y]] = -rate
                else:
                    b += rate * h[y]
            matrix.append(coef)
            rhs.append(b)
        h.update(zip(states, solve(matrix, rhs)))
    return h


# Each branch substep has Poisson mean at most one. The cap limits the
# work spent resolving exceptionally small positive probabilities.
MAX_DEGREE = 512
RELATIVE_SCALE = 10**16


def decimal(x):
    """Convert a rational in the current decimal rounding direction."""
    return Decimal(x.numerator) / Decimal(x.denominator)


@lru_cache(maxsize=64)
def branch_plan(arrivals, duration, model):
    """Compute a common uniformization step for all observed-allele masks."""
    rows = reachable(arrivals, model)
    exits = {x: sum(row.values(), F(0)) for x, row in rows.items()}
    rate = max(exits.values(), default=F(0))
    if not rate:
        return 0, F(0), {}
    steps = ceil(rate * duration)
    mean = rate * duration / steps
    step = {}
    for x in rows:
        moves = {y: q / rate for y, q in rows[x].items() if y is not None}
        if exits[x] < rate:
            moves[x] = 1 - exits[x] / rate
        step[x] = moves
    return steps, mean, step


def edge_action(message, duration, model, degree):
    """Propagate nonnegative masses with directed rounding, preserving tip masks."""
    if not duration:
        return message, 0
    arrivals = tuple(sorted({x for _, x in message}))
    steps, mean, kernel = branch_plan(arrivals, duration, model)
    if not steps:
        return message, 0
    step = {
        x: [(y, decimal(value)) for y, value in row.items()]
        for x, row in kernel.items()
    }
    # Decimal.exp rounds to nearest. Evaluate at a directed bound of
    # the signed exponent and move outward by one representable number.
    p0 = decimal(-mean).exp()
    p0 = p0.next_minus() if getcontext().rounding == ROUND_FLOOR else p0.next_plus()
    mu = decimal(mean)
    for _ in range(steps):
        coeff = p0
        result = Counter({key: coeff * mass for key, mass in message.items()})
        for k in range(1, degree + 1):
            advanced = Counter()
            for (flags, x), mass in message.items():
                for y, p in step[x]:
                    advanced[flags, y] += mass * p
            message = advanced
            coeff = coeff * mu / k
            for key, mass in message.items():
                result[key] += mass * coeff
        message = result
    return message, steps


def join(left, right):
    """Pool ancestral material and retain the union of observed allele sets."""
    out = Counter()
    for (flags_a, a), p in left.items():
        for (flags_b, b), q in right.items():
            out[flags_a | flags_b, state(a + b)] += p * q
    return out


def group_rows(group, d):
    """Return histogram multiplicities and the fixed sample mask of a readout."""
    if set(group) == {"phased"}:
        rows = group["phased"]
        check(
            isinstance(rows, list)
            and rows
            and all(
                isinstance(a, str) and len(a) == d and set(a) <= set("01-")
                for a in rows
            ),
            "Use one phased string per chromosome",
        )
        return {state(rows): 1}, tuple(rows)
    check(
        set(group) == {"n", "counts"},
        "Expected a phased sample or green counts and a sample size",
    )
    m, r = group["n"], group["counts"]
    check(
        type(m) is int
        and m >= 1
        and isinstance(r, list)
        and len(r) == d
        and all(y is None or type(y) is int and 0 <= y <= m for y in r),
        "Invalid column totals",
    )
    # Add one labelled row at a time, grouping choices by their partial histograms.
    mask = "".join("-" if y is None else "0" for y in r)
    target = tuple(y or 0 for y in r)
    options = tuple(
        "".join(a) for a in product(*("-" if y is None else "01" for y in r))
    )
    current = {((), target): 1}
    for left in reversed(range(m)):
        out = Counter()
        for (x, remain), ways in current.items():
            for a in options:
                rest = tuple(y - int(s == "1") for y, s in zip(remain, a))
                if all(0 <= y <= left for y in rest):
                    out[state(x + (a,)), rest] += ways
        current = out
    return {x: ways for (x, _), ways in current.items()}, (mask,) * m


def unrestricted_rows(mask):
    """Group all ordered calls with this missingness mask by their histogram."""
    counts = {(): 1}
    for row in mask:
        choices = [
            "".join(r) for r in product(*("-" if x == "-" else "01" for x in row))
        ]
        out = Counter()
        for x, ways in counts.items():
            for choice in choices:
                out[state(x + (choice,))] += ways
        counts = out
    return counts


def observed_alleles(rows):
    """Reserve two bits per site for the alleles seen at the tips."""
    flags = 0
    for a in rows:
        for i, bit in enumerate(a):
            if bit != "-":
                flags |= 1 << (2 * i + int(bit))
    return flags


def weighted_tip(groups, model, selection):
    w = model.weights
    message = {(0, ()): F(1)}
    for observed, mask in groups:
        assignments = unrestricted_rows(mask) if selection else observed
        tip = {}
        for x, ways in assignments.items():
            weight = prod(
                (w[i][int(j)] for a in x for i, j in enumerate(a) if j != "-"),
                start=F(1),
            )
            flags = observed_alleles(x) if selection else 0
            tip[flags, x] = ways * weight
        message = join(message, tip)
    return message


def mass_interval(score, selection, scale, exact):
    """Bound a joint probability before any division for ascertainment."""
    if exact:
        mass, _ = score(selection, 0, F)
        check(0 < mass <= 1, "Invalid exact sample probability")
        return mass, mass

    def projected(degree, direction):
        with localcontext(Context(prec=48, rounding=direction)) as ctx:
            ctx.traps[Underflow] = True
            mass, substeps = score(selection, degree, decimal)
            return F(mass), substeps

    degree = 24
    while True:
        lower, steps = projected(degree, ROUND_FLOOR)
        check(lower > 0, "Unable to resolve a positive sample probability")
        # Each omitted tail is at most 2/(degree+1)!. The total input
        # weight times the root bound controls the loss after all joins.
        # Recompute the number of substeps when the cutoff changes.
        numerator = 2 * steps * scale
        if numerator * RELATIVE_SCALE <= lower * factorial(degree + 1):
            break
        while numerator * RELATIVE_SCALE > lower * factorial(degree + 1):
            degree += 1
            check(
                degree <= MAX_DEGREE,
                "Required Poisson degree exceeds the computation limit",
            )
    upper, upper_steps = projected(degree, ROUND_CEILING)
    check(steps == upper_steps, "Inconsistent propagation plans")
    upper = min(F(1), upper + numerator / factorial(degree + 1))
    check(0 < lower <= upper <= 1, "Inconsistent probability enclosure")
    check(
        (upper - lower) * (RELATIVE_SCALE // 2) <= lower,
        "Insufficient precision for the sample probability",
    )
    return lower, upper


def likelihood_bounds(tree, mutation, samples, variable=False):
    """Return rational lower and upper bounds on the joint or selected score."""
    mutation = tuple(tuple(map(rational, pair)) for pair in mutation)
    d = len(mutation)
    check(
        type(variable) is bool and samples,
        "Supply sample groups and a boolean selection flag",
    )
    taxa = set()
    totals = [0] * d
    green = [0] * d
    exact = True

    def prepare(node, root=False):
        nonlocal exact
        m = Model(mutation, rational(node["coal"]), tuple(map(rational, node["cuts"])))
        keys = {"coal", "cuts"} if root else {"coal", "cuts", "time"}
        t = F(0) if root else rational(node["time"])
        check(t >= 0, "Invalid branch duration")
        exact = exact and not t
        if "children" in node:
            check(
                set(node) == keys | {"children"} and len(node["children"]) == 2,
                "Use a binary tree and specify time only below the root",
            )
            left, right = map(prepare, node["children"])

            def raw(selection, degree, cast):
                a, steps_a = left(selection, degree, cast)
                b, steps_b = right(selection, degree, cast)
                return join(a, b), steps_a + steps_b
        else:
            name = node["name"]
            check(
                set(node) == keys | {"name"} and name in samples and name not in taxa,
                "Check population names and branch fields",
            )
            taxa.add(name)
            groups = samples[name]
            check(
                isinstance(groups, list) and groups, "Specify sample groups at each tip"
            )
            prepared = [group_rows(g, d) for g in groups]
            for ways, _ in prepared:
                example = next(iter(ways))
                for i, k in enumerate(loads(example, d)):
                    totals[i] += k
                    green[i] += sum(a[i] == "1" for a in example)

            @lru_cache(maxsize=2)
            def tip(selection):
                return weighted_tip(prepared, m, selection)

            def raw(selection, degree, cast):
                return {x: cast(q) for x, q in tip(selection).items()}, 0

        if not root:

            def branch(selection, degree, cast):
                values, used = raw(selection, degree, cast)
                out, steps = edge_action(values, t, m, degree)
                return out, used + steps

            return branch

        def score(selection, degree, cast):
            arrivals, steps = raw(selection, degree, cast)
            required = (1 << (2 * d)) - 1 if selection else 0
            accepted = {
                x: mass for (flags, x), mass in arrivals.items() if flags == required
            }
            h = root_values(tuple(sorted(accepted)), m)
            return sum(
                (mass * cast(h[x]) for x, mass in accepted.items()), start=cast(F(0))
            ), steps

        return score, m.weights

    score, weights = prepare(tree, root=True)
    check(taxa == set(samples), "The samples and tree must have the same populations")
    if variable:
        check(
            all(k >= 2 for k in totals),
            "Each variable site requires at least two observations",
        )
        check(
            all(0 < a < b for a, b in zip(green, totals)),
            "The observed block must pass selection",
        )
    scale = prod(
        (sum(w) ** (k - 1) for k, w in zip(totals, weights) if k),
        start=F(1),
    )
    lower, upper = mass_interval(score, False, scale, exact)
    if not variable:
        return lower, upper
    lo, hi = mass_interval(score, True, scale, exact)
    check(lower <= hi, "Observed mass exceeds the selection probability")
    return lower / hi, min(F(1), upper / lo)


def as_probability(lower, upper):
    """Choose a floating-point value only when its relative accuracy is resolved."""
    check(0 < lower <= upper <= 1, "Invalid probability interval")
    value = float((lower + upper) / 2)
    error = max(abs(F(value) - lower), abs(F(value) - upper))
    check(
        error * 10**12 <= lower, "Probability outside the resolved floating-point range"
    )
    return value


def likelihood(tree, mutation, samples, variable=False):
    """Score one linked block. Return exact fractions when the bounds coincide."""
    lo, hi = likelihood_bounds(tree, mutation, samples, variable)
    return lo if lo == hi else as_probability(lo, hi)


def infer(candidates, blocks):
    """Posterior probabilities on a finite prior grid for independent blocks."""
    check(candidates and blocks, "Supply candidate trees and data")
    values = []
    for candidate in candidates:
        mass = rational(candidate["prior"])
        check(mass > 0, "Use positive prior masses")
        lo = hi = F(1)
        for block in blocks:
            a, b = likelihood_bounds(candidate["tree"], **block)
            lo *= a
            hi *= b
        with localcontext(Context(prec=48)):
            ll = float(decimal((lo + hi) / 2).ln())
        check(isfinite(ll) and (hi - lo) * 10**12 <= lo, "Unresolved grid likelihood")
        values.append((ll, mass * lo, mass * hi))
    low = sum(lo for _, lo, _ in values)
    high = sum(hi for _, _, hi in values)
    return [
        {
            "log_likelihood": ll,
            "posterior": as_probability(lo / high, min(F(1), hi / low)),
        }
        for ll, lo, hi in values
    ]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    print(
        json.dumps(
            infer(
                **json.loads(parser.parse_args().data.read_text(), parse_float=Decimal)
            ),
            indent=2,
        )
    )
