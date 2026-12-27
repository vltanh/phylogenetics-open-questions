"""Exact sufficient ASTRAL-Pro GDL margins using ancestral edges only."""
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import prod


ONE = Fraction(1)
FULL = 31


@dataclass(frozen=True)
class Tip:
    name: str
    survival: Fraction


@dataclass(frozen=True)
class Fork:
    children: tuple
    no_duplication: Fraction
    no_loss: Fraction


def read_tree(obj):
    if "taxon" in obj:
        return Tip(obj["taxon"], probability(obj.get("survival", "1")))
    a, b = obj["children"]
    return Fork((read_tree(a), read_tree(b)),
                probability(obj.get("no_duplication", "1")),
                probability(obj.get("no_loss", "1")))


def probability(value):
    if type(value) not in (str, int):
        raise ValueError("give exact probabilities as a string or integer")
    p = Fraction(value)
    if not 0 < p <= 1:
        raise ValueError("probability must lie in (0, 1]")
    return p


def tips(tree):
    if isinstance(tree, Tip):
        yield tree
    else:
        for child in tree.children:
            yield from tips(child)


def multiply(a, b):
    out = {}
    for x, p in a.items():
        for y, q in b.items():
            if not x & y:
                out[x | y] = out.get(x | y, 0) + p * q
    return {mask: value for mask, value in out.items() if value}


def compose_yule(g, p):
    """Compose g with the one-copy Yule PGF having no-birth probability p."""
    if p == 1:
        return g
    h = {m: value for m, value in g.items() if m}
    out = {0: ONE}
    power = {0: ONE}
    for k in range(1, 6):
        power = multiply(power, h)
        factor = (1-p)**(k-1) / p**k
        for m, value in power.items():
            out[m] = out.get(m, 0) + factor * value
    return out


def moment_and_paths(tree, selected):
    if isinstance(tree, Tip):
        out = {0: ONE, 16: ONE}   # mark every ancestral copy in the fifth variable
        if tree.name in selected:
            mark = selected[tree.name]
            out[mark] = out[mark | 16] = ONE
        return out, ONE, ONE, tree.name in selected
    left, right = tree.children
    a, a_dup, a_loss, a_selected = moment_and_paths(left, selected)
    b, b_dup, b_loss, b_selected = moment_and_paths(right, selected)
    paths_selected = a_selected or b_selected
    loss = a_loss * b_loss * (tree.no_loss if paths_selected else ONE)
    return (compose_yule(multiply(a,b),tree.no_duplication),
            a_dup * b_dup * tree.no_duplication, loss, paths_selected)


def derivative(tree, probe):
    """Get the probability generating function and derivative in a total-count marker."""
    if isinstance(tree, Tip):
        value = probe.get(tree.name, ONE)
        return value, value
    left, right = (derivative(child, probe) for child in tree.children)
    g = left[0] * right[0]
    g_prime = left[1] * right[0] + left[0] * right[1]
    p = tree.no_duplication
    denominator = 1 - (1-p)*g
    return p*g / denominator, p*g_prime / denominator**2


def weighted_presence(tree, survival):
    labels = tuple(survival)
    return sum((-1)**k * derivative(tree,{x: 1-survival[x] for x in subset})[1]
               for k in range(len(labels)+1) for subset in combinations(labels,k))


def report(tree):
    available = {t.name: t.survival for t in tips(tree)}
    n = len(available)
    if n < 4 or len(list(tips(tree))) != n:
        raise ValueError("need at least four distinct taxa")
    for quartet in combinations(sorted(available),4):
        selected = {name: 1 << i for i, name in enumerate(quartet)}
        g, no_dup, no_loss, _ = moment_and_paths(tree,selected)
        # In the no-duplication history all entries have exactly one copy.
        bad = g[FULL] - n * no_dup
        coefficient = no_dup * no_loss - bad
        survival = {x: available[x] for x in quartet}
        all_survive = prod(survival.values())
        exact_bad = weighted_presence(tree, survival) - n * no_dup * all_survive
        survival_aware = no_dup * no_loss * all_survive - exact_bad
        yield quartet, coefficient, survival_aware
