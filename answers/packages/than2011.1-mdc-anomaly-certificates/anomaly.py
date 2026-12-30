"""Exact rooted MDC anomaly tests from a binary tree with rational survivals."""

import argparse
import json
from collections import Counter, defaultdict
from dataclasses import dataclass, replace
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb
from pathlib import Path


@dataclass
class Model:
    names: tuple[str, ...]
    children: dict[int, tuple[int, int]]
    survival: dict[int, Fraction]

    @property
    def root(self):
        return (1 << len(self.names)) - 1

    def mask(self, names):
        if not isinstance(names, list) or not names or len(set(names)) != len(names):
            raise ValueError("Expected a nonempty list of distinct leaf names")
        return sum(1 << self.names.index(name) for name in names)


def read_model(data):
    names = []
    children = {}

    def visit(node):
        if isinstance(node, str) and node and node not in names:
            names.append(node)
            return 1 << (len(names) - 1)
        if not isinstance(node, list) or len(node) != 2:
            raise ValueError("Use binary pairs and distinct nonempty leaf names")
        a, b = map(visit, node)
        children[a | b] = (a, b)
        return a | b

    root = visit(data["tree"])
    model = Model(tuple(names), children, {root: Fraction(0)})
    for labels, expression in data.get("survival", []):
        mask = model.mask(labels)
        if mask not in children or mask in model.survival:
            raise ValueError(
                f"Expected one proper internal clade per entry, got {labels}"
            )
        if not isinstance(expression, str):
            raise TypeError("Use quoted rational survivals such as 7/10")
        value = Fraction(expression)
        if not 0 < value < 1:
            raise ValueError("Every survival must lie strictly between zero and one")
        model.survival[mask] = value
    if set(children).difference(model.survival):
        raise ValueError("Missing an internal survival parameter")
    return model


@cache
def sequence(k, q):
    """Integrate the prescribed-pair waiting equations one merger at a time."""
    coefficients = {comb(k, 2): Fraction(1)}
    values = []
    for remaining in range(k, 0, -1):
        values.append(sum(v * q**i for i, v in coefficients.items()))
        if remaining == 1:
            break
        rate = comb(remaining - 1, 2)
        updated = defaultdict(Fraction)
        for i, v in coefficients.items():
            updated[rate] += v / (i - rate)
            updated[i] -= v / (i - rate)
        coefficients = updated
    return tuple(values)


def advance(state, q):
    """Propagate pure, other and completed counts by the event multiplicities."""
    current = {state: 1}
    out = defaultdict(Fraction)
    for mass in sequence(state[0] + state[1], q):
        future = Counter()
        for (a, b, c), multiplicity in current.items():
            if mass:
                out[a, b, c] += multiplicity * mass
            if a >= 2:
                future[a - 1, b, c] += multiplicity * comb(a, 2)
            if a and b:
                future[a - 1, b, c + 1] += multiplicity * a * b
            if b >= 2:
                future[a, b - 1, c] += multiplicity * comb(b, 2)
        current = future
    return out


def clade_costs(model):
    """Compute expected extra lineages without enumerating gene trees."""

    @cache
    def evolve(state, q):
        return advance(state, q)

    @cache
    def walk(mask, target):
        if mask not in model.children:
            return {(1, 0, 0) if target else (0, 1, 0): Fraction(1)}
        a, b = model.children[mask]
        incoming = defaultdict(Fraction)
        for (i, p), (j, r) in product(
            walk(a, a & target).items(), walk(b, b & target).items()
        ):
            incoming[tuple(x + y for x, y in zip(i, j, strict=True))] += p * r
        law = defaultdict(Fraction)
        for state, probability in incoming.items():
            for result, factor in evolve(state, model.survival[mask]).items():
                law[result] += probability * factor
        if sum(law.values()) != 1 or min(law.values()) < 0:
            raise ArithmeticError("Invalid transition weights")
        return law

    weights = {}
    for target in range(1, model.root + 1):
        law = walk(model.root, target)
        if any(a + b != 1 or a + c < 1 for a, b, c in law):
            raise ArithmeticError("Incomplete root histories")
        weights[target] = sum((a + c - 1) * v for (a, _, c), v in law.items())
    return weights


def splits(mask):
    """Orient each unordered split toward the first bit."""
    anchor = mask & -mask
    other = mask ^ anchor
    b = other
    while b:
        yield mask ^ b, b
        b = (b - 1) & other


def nni_differences(model, weights):
    for children in model.children.values():
        for child, sibling in (children, children[::-1]):
            if child in model.children:
                for grandchild in model.children[child]:
                    yield weights[grandchild | sibling] - weights[child]


def census(model, weights):
    """Count labeled topologies by their score vectors."""

    @cache
    def collect(mask):
        if mask.bit_count() == 1:
            return Counter({weights[mask]: 1})
        result = Counter()
        for a, b in splits(mask):
            for (u, n), (v, m) in product(collect(a).items(), collect(b).items()):
                key = tuple(
                    x + y + z for x, y, z in zip(u, v, weights[mask], strict=True)
                )
                result[key] += n * m
        return result

    return collect(model.root)


def solve(model, count_all=False):
    weights = clade_costs(model)
    scores = {}
    counts = {}
    representatives = {}
    for mask in range(1, model.root + 1):
        if mask.bit_count() == 1:
            scores[mask], counts[mask] = Fraction(0), 1
            representatives[mask] = model.names[mask.bit_length() - 1]
            continue
        for a, b in splits(mask):
            score = weights[mask] + scores[a] + scores[b]
            if mask not in scores or score < scores[mask]:
                scores[mask] = score
                representatives[mask] = [representatives[a], representatives[b]]
                counts[mask] = 0
            if score == scores[mask]:
                counts[mask] += counts[a] * counts[b]
    root = model.root
    reference = sum((weights[m] for m in model.children), Fraction(0))
    local = min(nni_differences(model, weights), default=None)
    if reference > scores[root]:
        status = "strict anomaly"
    elif counts[root] > 1:
        status = "optimal tie"
    else:
        status = "unique optimum"
    answer = {
        "classification": status,
        "reference_score": str(reference),
        "best_score": str(scores[root]),
        "improvement": str(reference - scores[root]),
        "optimum_count": counts[root],
        "one_optimum": representatives[root],
        "least_nni_gap": None if local is None else str(local),
    }
    if count_all:
        table = census(model, {k: (v,) for k, v in weights.items()})
        answer["strictly_better"] = sum(n for (s,), n in table.items() if s < reference)
        answer["equal_to_reference"] = table[reference,]
    return answer


def interpolate(rows, rates):
    """Return coefficients of the edge powers by exact elimination."""
    n = len(rows)
    a = [[x**r for r in rates] + [y] for x, y in rows]
    for i in range(n):
        j = next(j for j in range(i, n) if a[j][i])
        a[i], a[j] = a[j], a[i]
        a[i] = [v / a[i][i] for v in a[i]]
        for j in range(n):
            if j != i:
                a[j] = [v - a[j][i] * u for u, v in zip(a[i], a[j], strict=True)]
    return tuple(row[-1] for row in a)


def axis(model, edge):
    """Census of score differences as polynomials in one edge survival."""
    key = model.mask(edge)
    if key not in model.children or key == model.root:
        raise ValueError("Choose a proper internal clade for the axis")
    size = key.bit_count()
    rates = [comb(k, 2) for k in range(1, size + 1)]
    samples = []
    for i in range(size):
        q = Fraction(1, i + 2)
        law = clade_costs(replace(model, survival={**model.survival, key: q}))
        samples.append((q, law))
    weights = {
        a: interpolate([(q, w[a]) for q, w in samples], rates)
        for a in range(1, model.root + 1)
    }
    reference = tuple(sum(weights[a][i] for a in model.children) for i in range(size))
    table = census(model, weights)
    return {
        "edge": edge,
        "exponents": rates,
        "contrasts": [
            {
                "coefficients": [
                    str(v - u) for u, v in zip(reference, row, strict=True)
                ],
                "multiplicity": count,
            }
            for row, count in sorted(table.items())
        ],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument(
        "--census", action="store_true", help="count all lower and tied trees"
    )
    parser.add_argument(
        "--axis", nargs="+", metavar="LEAF", help="contrast polynomials on an edge"
    )
    args = parser.parse_args()
    try:
        model = read_model(json.loads(args.input.read_text()))
        answer = solve(model, args.census)
        if args.axis:
            answer["axis"] = axis(model, args.axis)
    except (ValueError, KeyError, TypeError, ZeroDivisionError) as error:
        parser.error(str(error))
    print(json.dumps(answer, indent=2))


if __name__ == "__main__":
    main()
