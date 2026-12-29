"""Compare the count generator and likelihood to independent finite checks."""

import json
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, exp, prod
from pathlib import Path

import linked
import verify_numerics
from paired_markers import (
    TYPES,
    Branch,
    Rates,
    counts,
    likelihood,
    root_values,
    transition_rates,
)


def labelled_transitions(lineages, rates):
    """Iterate distinct chromosome identities before taking the count projection."""
    moves = Counter()
    for i, lineage in enumerate(lineages):
        before = list(lineages[:i] + lineages[i + 1 :])
        a, b = lineage
        if a is not None:
            moves[counts(before + [(1 - a, b)])] += rates.mutation_a
        if b is not None:
            moves[counts(before + [(a, 1 - b)])] += rates.mutation_b
        if a is not None and b is not None:
            moves[counts(before + [(a, None), (None, b)])] += rates.recombination
    for i, j in combinations(range(len(lineages)), 2):
        keep = [x for k, x in enumerate(lineages) if k not in (i, j)]
        pairs = tuple({x, y} - {None} for x, y in zip(lineages[i], lineages[j]))
        if any(len(pair) > 1 for pair in pairs):
            moves[None] += rates.coalescence
        else:
            merged = tuple(next(iter(pair)) if pair else None for pair in pairs)
            moves[counts(keep + [merged])] += rates.coalescence
    return moves


def same_genealogy(x, y, c, mutation):
    """Integrate the forward mutation probabilities over one exponential time."""
    total = F(0)
    for modes in product(range(2), repeat=len(mutation)):
        decay = 0
        coefficient = F(1)
        for i, (u, v) in enumerate(mutation):
            a, b = x[i], y[i]
            pi = (v / (u + v), u / (u + v))
            coefficient *= pi[int(a)]
            if modes[i]:
                coefficient *= int(a == b) - pi[int(b)]
                decay += 2 * (u + v)
            else:
                coefficient *= pi[int(b)]
        total += coefficient * c / (c + decay)
    return total


def tests_for_general_blocks():
    c = F(2)
    mutation = ((F(1, 3), F(1, 2)), (F(1), F(1, 5)), (F(2), F(1)))
    tree = {"name": "A", "coal": c, "cuts": []}

    # The single-site stationary count law is beta-binomial.
    def rising(a, k):
        return prod(a + i for i in range(k))

    u, v = mutation[0]
    m = 5
    for k in range(m + 1):
        p = linked.likelihood(tree, mutation[:1], {"A": [{"n": m, "counts": [k]}]})
        expected = (
            comb(m, k)
            * rising(2 * u / c, k)
            * rising(2 * v / c, m - k)
            / rising(2 * (u + v) / c, m)
        )
        assert p == expected

    x, y = "000", "101"
    tree["cuts"] = [0, 0]
    p = linked.likelihood(tree, mutation, {"A": [{"phased": [x, y]}]})
    assert p == same_genealogy(x, y, c, mutation)
    tree["cuts"] = [F(1), F(2)]
    p = linked.likelihood(tree, mutation, {"A": [{"phased": ["000", "-1-"]}]})
    expect = same_genealogy("0", "1", c, mutation[1:2])
    for i in (0, 2):
        expect *= mutation[i][1] / sum(mutation[i])
    assert p == expect
    model = linked.Model(mutation, c, tuple(tree["cuts"]))
    transitions = linked.transitions(("0-1",), model)
    assert transitions[("--1", "0--")] == 3
    assert linked.transitions(("--1", "0--"), model)[("0-1",)] == c

    # Deleting an uncalled intervening column adds the flanking cut rates.
    full = linked.likelihood(tree, mutation, {"A": [{"phased": ["0-0", "1-1"]}]})
    collapsed = linked.likelihood(
        {**tree, "cuts": [3]},
        mutation[::2],
        {"A": [{"phased": ["00", "11"]}]},
    )
    assert full == collapsed

    # Exact unphased masses and selection by the joint event.
    tree["cuts"] = [F(2)]
    haplotypes = ["".join(a) for a in product("01", repeat=2)]
    totals = Counter()
    for x, y in product(haplotypes, repeat=2):
        sample = {"A": [{"phased": [x, y]}]}
        total = tuple(int(a) + int(b) for a, b in zip(x, y))
        totals[total] += linked.likelihood(tree, mutation[:2], sample)
    assert sum(totals.values()) == 1
    for r, p in totals.items():
        datum = {"A": [{"n": 2, "counts": list(r)}]}
        assert p == linked.likelihood(tree, mutation[:2], datum)
    datum = {"A": [{"n": 2, "counts": [1, 1]}]}
    assert linked.likelihood(tree, mutation[:2], datum, variable=True) == 1
    assert linked.likelihood(
        tree, mutation[:2], {"A": [{"n": 2, "counts": [1, None]}]}
    ) == sum(p for r, p in totals.items() if r[0] == 1)
    assert linked.likelihood(tree, mutation[:2], {"A": [{"phased": ["--"]}]}) == 1
    for missing in (
        [{"n": 2, "counts": [3, None]}],
        [{"phased": ["1"]}],
        [{"phased": ["1x"]}],
    ):
        try:
            linked.likelihood(tree, mutation[:2], {"A": missing})
        except ValueError:
            continue
        raise AssertionError(missing)

    example = json.loads(Path(__file__).with_name("example.json").read_text())
    grid = linked.infer(**example)
    expected = (0.3478972567, 0.1566865515, 0.3435627945, 0.1518533972)
    for entry, q in zip(grid, expected, strict=True):
        assert abs(entry["posterior"] - q) < 1e-9
    assert abs(sum(row["posterior"] for row in grid) - 1) < 1e-12
    # An independent selection denominator by direct enumeration over called alleles.
    candidate = example["candidates"][2]["tree"]
    data = example["blocks"][0]
    selected = 0
    observed = 0
    for a, b, g in product(haplotypes, repeat=3):
        sample = {i: [{"phased": [h]}] for i, h in zip("ABC", (a, b, g))}
        p = linked.likelihood(candidate, data["mutation"], sample)
        if all(len({a[j], b[j], g[j]}) == 2 for j in range(2)):
            selected += p
        if a == b == "00" and g == "11":
            observed = p
    assert abs(observed / selected - exp(grid[2]["log_likelihood"])) < 1e-12


def covariance(c, ua, ub, r):
    a, b = 4 * ua, 4 * ub
    e = 3 * c + a + b + r * ((2 * c + a + b) / (6 * c + a + b))
    d = c + a + b + 2 * r * (1 - c / e)
    return c * a * b / ((c + a) * (c + b)) / (4 * d)


def general_pair(frequencies, model):
    rows = tuple(
        "".join("-" if j is None else str(j) for j in a)
        for a, m in zip(TYPES, frequencies)
        for _ in range(m)
    )
    result = Counter()
    for target, q in linked.transitions(linked.state(rows), model).items():
        k = (
            None
            if target is None
            else counts(
                tuple(tuple(None if j == "-" else int(j) for j in a) for a in target)
            )
        )
        result[k] += q
    return result


def main():
    positive = Rates(F(3), F(7, 5), F(1, 4), F(5, 7))
    zero_recomb = positive._replace(recombination=F(0))
    tests_for_general_blocks()
    verify_numerics.run()
    model = linked.Model(
        ((positive.mutation_a,) * 2, (positive.mutation_b,) * 2),
        positive.coalescence,
        (positive.recombination,),
    )
    for n in range(5):
        for states in product(TYPES, repeat=n):
            assert transition_rates(counts(states), positive) == labelled_transitions(
                states, positive
            )
            if n <= 3:
                assert general_pair(counts(states), model) == transition_rates(
                    counts(states), positive
                )

    complete = TYPES[4:]
    states = {counts((x, y)) for x, y in product(complete, repeat=2)}
    for rates in (positive, zero_recomb):
        masses = root_values(states, rates, (True, True))
        joint = {(x, y): masses[counts((x, y))] for x, y in product(complete, repeat=2)}
        assert sum(joint.values()) == 1
        c, _, ua, ub = rates
        both_equal = sum(p for (x, y), p in joint.items() if x == y)
        same_a = sum(p for (x, y), p in joint.items() if x[0] == y[0])
        same_b = sum(p for (x, y), p in joint.items() if x[1] == y[1])
        assert same_a == (1 + c / (c + 4 * ua)) / 2
        assert same_b == (1 + c / (c + 4 * ub)) / 2
        cov = covariance(c, ua, ub, rates.recombination)
        assert both_equal - same_a * same_b == cov > 0
        assert cov > covariance(c, ua, ub, rates.recombination + 1)
    # Unequal finite branches meet in the root population.
    a, b = 0.2, 0.6
    joined = {
        (x, y): likelihood(
            (Branch(a, positive, observed=(x,)), Branch(b, positive, observed=(y,))),
            positive,
        )
        for x, y in product(complete, repeat=2)
    }
    assert abs(sum(joined.values()) - 1) < 1e-12
    same = sum(p for (x, y), p in joined.items() if x[0] == y[0])
    c, _, ua, _ = positive
    expected = (1 + exp(-2 * float(ua) * (a + b)) * float(c / (c + 4 * ua))) / 2
    assert abs(same - expected) < 1e-12
    for datum in ((0, 0), (0, 1)):
        n = likelihood(
            (
                Branch(a, positive, observed=((datum[0], None),)),
                Branch(b, positive, observed=((datum[1], None),)),
            ),
            positive,
        )
        expanded = sum(p for (x, y), p in joined.items() if (x[0], y[0]) == datum)
        assert abs(n - expanded) < 1e-12

    print(
        "PASS labelled rates, linked blocks, phase sums, interval bounds, SNAPP, selection and pruning."
    )


if __name__ == "__main__":
    main()
