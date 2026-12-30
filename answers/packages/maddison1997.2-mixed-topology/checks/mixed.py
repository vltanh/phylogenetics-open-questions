"""Exact mixed-event tree likelihood, joint search and posterior attribution.

Use a string for a taxon and a pair of subtrees for a binary fork. Input
rates may be integers, decimal numbers or rational strings. The panels
give the number of terminal opportunities and independent gene trees.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
import json
from math import comb, prod
from pathlib import Path


def canonical(nodes):
    return tuple(sorted(nodes, key=repr))


def fork(left, right):
    if left is None or right is None:
        return left if right is None else right
    return canonical((left, right))


def tree(t):
    if isinstance(t, str) and t:
        return t
    if not isinstance(t, (list, tuple)) or len(t) != 2:
        raise ValueError("Expected a taxon or a binary fork.")
    a, b = map(tree, t)
    if taxa(a) & taxa(b):
        raise ValueError("Duplicate leaf label.")
    return fork(a, b)


@cache
def taxa(t):
    return frozenset([t]) if isinstance(t, str) else taxa(t[0]) | taxa(t[1])


@cache
def trees(labels):
    if len(labels) == 1:
        return (next(iter(labels)),)
    first = min(labels)
    out = []
    for size in range(len(labels)-1):
        for group in combinations(sorted(labels - {first}), size):
            left = frozenset([first, *group])
            out.extend(fork(a, b) for a in trees(left) for b in trees(labels-left))
    return tuple(out)


def checked(law):
    if sum(law.values()) != 1 or any(x < 0 for x in law.values()):
        raise ArithmeticError("Expected a probability law.")
    return {s: p for s, p in law.items() if p}


@cache
def resolve(forest, q):
    """At the root q=0. Mark excess lineages on leaving a finite edge."""
    k = len(forest)
    if k < 2:
        return {(forest, 0): Q(1)}
    total = q + (1-q)*comb(k, 2)
    out = defaultdict(Q)
    out[forest, k-1] += q/total
    for a, b in combinations(forest, 2):
        other = [s for s in forest if s != a and s != b]
        for key, p in resolve(canonical([*other, fork(a, b)]), q).items():
            out[key] += p * (1-q)/total
    return checked(out)


@cache
def lineage(t, subset, q, root):
    if not subset:
        return {((), 0): Q(1)}
    if isinstance(t, str):
        return {((t,), 0): Q(1)}
    children = [lineage(c, subset & taxa(c), q, False) for c in t]
    out = defaultdict(Q)
    for (a, u), (b, v) in product(*(child.items() for child in children)):
        f, i = a
        g, j = b
        for (old, extra), z in resolve(canonical(f+g), Q(0) if root else q).items():
            out[old, i+j+extra] += u*v*z
    return checked(out)


@cache
def prehistory(t, q, duplicate):
    """Condition on the duplication indicator and sum over retained copies."""
    labels = sorted(taxa(t))
    out = defaultdict(Q)
    for bits in product(range(1 + int(duplicate)), repeat=len(labels)):
        subset = frozenset(x for x, b in zip(labels, bits) if b)
        a = lineage(t, subset, q, True)
        b = lineage(t, taxa(t)-subset, q, True)
        for ((u, i), x), ((v, j), y) in product(a.items(), b.items()):
            g = fork(u[0] if u else None, v[0] if v else None)
            out[g, i+j] += x*y/(2**len(labels) if duplicate else 1)
    return checked(out)


@cache
def replace(t, recipient, donor):
    """An actual sampled-tip pulse, with the previous recipient deleted."""
    if isinstance(t, str):
        if t == recipient:
            return None
        if t == donor:
            return fork(t, recipient)
        return t
    return fork(*(replace(c, recipient, donor) for c in t))


@cache
def conditional(t, q, duplicate, moves):
    """Joint probability of the observed tree and the silent history mark."""
    if not moves:
        return prehistory(t, q, duplicate)
    pairs = tuple(permutations(sorted(taxa(t)), 2))
    out = defaultdict(Q)
    for (gene, mark), mass in conditional(t, q, duplicate, moves-1).items():
        for r, d in pairs:
            out[replace(gene, r, d), mark] += mass/len(pairs)
    return checked(out)


def parameter(x):
    if type(x) not in (int, str, Q, float):
        raise ValueError("Supply a rational number.")
    return Q(str(x))


def rates(values):
    d, q, h = map(parameter, values)
    if not (0 <= d <= 1 and 0 < q < 1 and 0 <= h < 1):
        raise ValueError("Require 0 <= d <= 1, 0 < q < 1 and 0 <= h < 1.")
    return d, q, h


def law(t, parameters, steps):
    """Joint masses keyed by gene tree, duplication, replacements, excess."""
    d, q, h = rates(parameters)
    if len(taxa(t)) < 3 or type(steps) is not int or steps < 0:
        raise ValueError("Need at least three species and nonnegative integer opportunities.")
    out = defaultdict(Q)
    for copied, w in enumerate((1-d, d)):
        for m in range(steps+1):
            weight = w*comb(steps, m)*h**m*(1-h)**(steps-m)
            if weight:
                for (g, e), p in conditional(t, q, copied, m).items():
                    out[g, copied, m, e] += weight*p
    return checked(out)


def summarize(history):
    """Probability and unnormalized moments by gene tree."""
    values = defaultdict(lambda: [Q(0)]*5)
    for (g, dup, moves, extra), p in history.items():
        record = values[g]
        record[0] += p
        record[1] += p*dup
        record[2] += p*moves
        record[3] += p*extra
        record[4] += p*int(dup > 0 and moves > 0 and extra > 0)
    return values


def infer(panels, grid):
    """Uniform prior on all rooted trees, independent weighted parameter grid."""
    data = Counter()
    for steps, genes in panels:
        if type(steps) is not int or steps < 0:
            raise ValueError("Exposure must be a nonnegative integer.")
        data.update((steps, tree(t)) for t in genes)
    if not data or not grid:
        raise ValueError("Provide gene trees and a rate grid.")
    labels = taxa(next(iter(data))[1])
    if any(taxa(t) != labels for _, t in data):
        raise ValueError("All trees must cover the same taxa.")
    prior = defaultdict(Q)
    for weight, pars in grid:
        weight = parameter(weight)
        if weight < 0:
            raise ValueError("Negative prior weight.")
        prior[rates(pars)] += weight
    if not sum(prior.values()):
        raise ValueError("The prior needs positive mass.")
    joint = {}
    latent = {k: [Q(0)]*4 for k in data}
    for t in trees(labels):
        for pars, weight in prior.items():
            if not weight:
                continue
            tables = {s: summarize(law(t, pars, s)) for s in sorted({s for s, _ in data})}
            value = weight*prod(tables[s][g][0]**count for (s, g), count in data.items())
            joint[t, pars] = value
            if value:
                for (s, g), target in latent.items():
                    mass, *moments = tables[s][g]
                    for j, moment in enumerate(moments):
                        target[j] += value*moment/mass
    evidence = sum(joint.values())
    if not evidence:
        raise ValueError("Observations have zero prior predictive probability.")
    posterior = {key: p/evidence for key, p in joint.items()}
    topology, params = defaultdict(Q), defaultdict(Q)
    for (t, pars), p in posterior.items():
        topology[t] += p
        params[pars] += p
    return checked(posterior), checked(topology), checked(params), {
        k: tuple(v/evidence for v in entries) for k, entries in latent.items()
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("configuration", type=Path)
    args = parser.parse_args()
    try:
        config = json.loads(args.configuration.read_text(), parse_float=Q)
        joint, top, params, latent = infer(config["panels"], config["grid"])
        winner = max(joint.values())
        result = {
            "joint_modes": [k for k, p in joint.items() if p == winner],
            "joint_mode_mass_each": winner,
            "tree_posterior": sorted(top.items(), key=lambda x: -x[1]),
            "parameter_posterior_d_q_h": list(params.items()),
            "marks": [{"steps": s, "gene": t, "duplication_probability": a,
                       "mean_transfers": b, "mean_excess": c, "probability_all_active": d}
                      for (s, t), (a, b, c, d) in latent.items()],
        }
        print(json.dumps(result, default=str, indent=2))
    except (ValueError, TypeError, KeyError, OSError, ZeroDivisionError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
