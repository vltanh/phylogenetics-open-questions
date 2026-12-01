#!/usr/bin/env python3
"""Evaluate and independently check the explicit birth-death rate region.

The closed-form traversal performs O(number of species-tree edges) real
arithmetic operations. `--model FILE` reads the example JSON format. The
reported floating-point margin is a numerical evaluation, not an interval
arithmetic certificate; values near zero should be evaluated at higher
precision before use. No copy-count truncation is used in the closed forms.

The self-check uses an independent killed-CTMC uniformization calculation
for the endpoint kernels and explicit continuous-time genealogies for the
history-event/compression implications. These checks are not Lean compilation.
"""
from dataclasses import dataclass
from math import exp, expm1, sqrt, prod, log
from pathlib import Path
from random import Random
import argparse
import json

from verify import graph_splits, leaves, project, prune


@dataclass(frozen=True)
class Edge:
    duplication: float
    loss: float
    duration: float

    def __post_init__(self):
        if min(self.duplication, self.loss, self.duration) < 0:
            raise ValueError("rates and durations must be nonnegative")


@dataclass(frozen=True)
class Node:
    edge: Edge
    label: int | None = None
    children: tuple = ()

    def __post_init__(self):
        if (self.label is None) != (len(self.children) == 2):
            raise ValueError("a node has a species label or exactly two children")


def kernels(e):
    l, m, t = e.duplication, e.loss, e.duration
    d = l-m
    a = t if d == 0 else expm1(d*t)/d
    den = 1+l*a
    p0 = m*a/den
    p1 = exp(d*t)/den**2
    no_event = exp(-(l+m)*t)
    b = l/(l+m)*(1-no_event) if l+m else 0.0
    return p0, p1, no_event, lambda z: no_event*z/(1-b*z)


def evaluate(tree, kernel=kernels):
    p0, p1, no_event, pgf = kernel(tree.edge)
    if tree.label is not None:
        return 1.0, pgf(1.0), 1-p0, pgf(1.0)
    a, b = (evaluate(c, kernel) for c in tree.children)
    return (p0+p1*a[0]*b[0], pgf(a[1]*b[1]),
            p1*a[2]*b[2], no_event*a[3]*b[3])


def report(tree):
    u, v, j, overlap = evaluate(tree)
    q = max(0.0, 1-u-v+overlap)
    margin = j-q
    result = dict(capped=u, no_loss=v, complete_capped=j, overlap=overlap,
                  adversarial_upper=q, witness_lower=j, margin=margin,
                  certified_region=margin > 1e-12,
                  initial_copies=1,
                  arithmetic="ordinary floating point; threshold tolerance 1e-12")
    if margin > 1e-12:
        factor = 1-(sqrt(j)-sqrt(q))**2
        result["geometric_error_factor"] = factor
        result["genes_for_error_at_most_0.05"] = (
            1 if factor == 0 else int(log(0.05)/log(factor))+1)
    return result


def parse_model(data):
    e = Edge(float(data["duplication"]), float(data["loss"]), float(data["duration"]))
    if "label" in data:
        return Node(e, int(data["label"]))
    return Node(e, children=tuple(parse_model(c) for c in data["children"]))


def shape(tree):
    return tree.label if tree.label is not None else tuple(shape(c) for c in tree.children)


def quartet(l, m):
    def leaf(a, t): return Node(Edge(l, m, t), a)
    ab = Node(Edge(l, m, 1), children=(leaf(0, 1), leaf(1, 1)))
    abc = Node(Edge(l, m, 1), children=(ab, leaf(2, 2)))
    return Node(Edge(l, m, 0), children=(abc, leaf(3, 3)))


def uniformized(e, no_loss=False, cap=80):
    """Independent finite generator calculation; overflow is killed.

    Each uniformization transition is derived from rates n*lambda and
    n*mu, without using the closed-form transition probabilities.
    """
    l, m, t = e.duplication, e.loss, e.duration
    nu = cap*(l+m)
    if nu == 0 or t == 0:
        return [0.0, 1.0]+[0.0]*(cap-1)
    a = [0.0]*(cap+1)
    a[1] = 1.0
    weight = exp(-nu*t)
    out = [weight*x for x in a]
    terms = int(nu*t+16*sqrt(nu*t)+100)
    for k in range(1, terms+1):
        b = [0.0]*(cap+1)
        for n, value in enumerate(a):
            b[n] += value*(1-n*(l+m)/nu)
            if n and not no_loss:
                b[n-1] += value*n*m/nu
            if n < cap:
                b[n+1] += value*n*l/nu
        a = b
        weight *= nu*t/k
        for n, value in enumerate(a):
            out[n] += weight*value
    return out


def ctmc_kernel(e):
    ordinary, free = uniformized(e), uniformized(e, no_loss=True)
    return ordinary[0], ordinary[1], free[1], lambda z: sum(
        mass*z**n for n, mass in enumerate(free))


def join(a, b):
    return b if a is None else a if b is None else (a, b)


def simulate(tree, rng):
    """An exact exponential-race simulation of a complete observed genealogy.

    The per-edge genealogy retains all duplication branching; losses are
    pruned and unary vertices suppressed. Flags are read from the history,
    while compressed splits are independently computed by graph edge cuts.
    """
    l, m, t = tree.edge.duplication, tree.edge.loss, tree.edge.duration

    def edge_history(time):
        if l+m == 0:
            return True, 1, True
        wait = rng.expovariate(l+m)
        if wait >= time:
            return True, 1, True
        if rng.random()*(l+m) < m:
            return None, 0, False
        a, na, fa = edge_history(time-wait)
        b, nb, fb = edge_history(time-wait)
        return join(a, b), na+nb, fa and fb

    skeleton, count, free = edge_history(t)
    cap_ok = tree.label is not None or count <= 1

    def continue_lineages(s):
        nonlocal cap_ok, free
        if s is None:
            return None
        if s is True:
            if tree.label is not None:
                return tree.label
            a, ka, fa = simulate(tree.children[0], rng)
            b, kb, fb = simulate(tree.children[1], rng)
            cap_ok = cap_ok and ka and kb
            free = free and fa and fb
            return join(a, b)
        return join(continue_lineages(s[0]), continue_lineages(s[1]))

    observed = continue_lineages(skeleton)
    return observed, cap_ok, free


def checks():
    rng = Random(20261130)
    edges = [Edge(0, 0, 0), Edge(0, 0.3, 1), Edge(0.3, 0, 1), Edge(0.2, 0.2, 1)]
    edges += [Edge(rng.random()*0.3, rng.random()*0.3, rng.random()*1.2)
              for _ in range(20)]
    kernel_checks = 0
    for e in edges:
        p0, p1, zero, pgf = kernels(e)
        a, f = uniformized(e), uniformized(e, no_loss=True)
        assert abs(sum(a)-1) < 2e-12
        for x, y in ((p0, a[0]), (p1, a[1]), (zero, f[1])):
            assert abs(x-y) < 2e-12
            kernel_checks += 1
        for z in (0.0, 0.2, 0.5, 0.8, 1.0):
            assert abs(pgf(z)-sum(v*z**n for n, v in enumerate(f))) < 2e-12
            kernel_checks += 1
    trees = [quartet(l, m) for l, m in ((0, 0.2), (0.2, 0), (0.1, 0.1),
                                      (0.25, 0.1), (0.2, 0.25))]
    # Branch-specific parameters and a nonzero stem.
    trees.append(Node(Edge(0.1, 0.04, 0.2), children=(
        Node(Edge(0.2, 0.1, 0.5), children=(
            Node(Edge(0.3, 0.2, 0.7), 0), Node(Edge(0.05, 0.2, 0.8), 1))),
        Node(Edge(0.15, 0.02, 0.4), children=(
            Node(Edge(0.1, 0.1, 0.9), 2), Node(Edge(0.2, 0.05, 0.6), 3))))))
    for tree in trees:
        exact, independent = evaluate(tree), evaluate(tree, ctmc_kernel)
        assert max(abs(a-b) for a, b in zip(exact, independent)) < 1e-10
        u, v, j, overlap = exact
        q = 1-u-v+overlap
        assert -1e-12 <= overlap <= j+1e-12 <= u+1e-12
        assert overlap <= v+1e-12
        assert q >= -1e-12 and j+q <= 1+1e-12
    simulations = 0
    actual_adversarial = 0
    for tree in (quartet(0.25, 0.1), quartet(0.5, 0.5), trees[-1]):
        species = shape(tree)
        taxa = frozenset(leaves(species))
        truth = graph_splits(species)
        counts = [0, 0, 0, 0]
        for _ in range(5000):
            gene, capped, free = simulate(tree, rng)
            present = frozenset() if gene is None else frozenset(leaves(gene))
            splits = frozenset() if gene is None else graph_splits(gene)
            witness = capped and present == taxa
            bad = not splits <= project(truth, present)
            actual_adversarial += bad
            assert not ((capped or free) and bad)
            assert not (capped and free) or witness
            if capped:
                restricted = prune(species, present)
                assert splits == (frozenset() if restricted is None else graph_splits(restricted))
            if witness:
                assert splits == truth
            for i, event in enumerate((capped, free, witness, capped and free)):
                counts[i] += event
            simulations += 1
        for observed, probability in zip(counts, evaluate(tree)):
            # A deliberately generous check of the independently simulated
            # event marginals; deterministic tests above verify the formulas.
            assert abs(observed/5000-probability) < 0.04
    assert actual_adversarial > 0
    example = report(quartet(0.25, 0.1))
    assert example["certified_region"]
    assert example["capped"]+example["no_loss"] < 1
    return dict(status="pass", closed_form_vs_generator_checks=kernel_checks,
                whole_tree_generator_comparisons=len(trees),
                explicit_genealogies=simulations,
                actual_adversarial_genealogies=actual_adversarial,
                example=example, lean_verification_record="checks/build-repair-verification.json")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--model", type=Path)
    args = parser.parse_args()
    result = report(parse_model(json.loads(args.model.read_text()))) if args.model else checks()
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
