"""Independent exact checks; these are evidence, not a Lean build."""
from __future__ import annotations

import json
import random
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import sympy as sp

from density import (SpeciesModel, leaves, gene_nodes, shape_messages,
                     weighted_unrooted, unrooted_density_certificate)


@lru_cache(None)
def shapes(n):
    if n == 1:
        return (None,)
    result = set()
    for k in range(1, n):
        for left in shapes(k):
            for right in shapes(n - k):
                result.add(tuple(sorted((left, right), key=repr)))
    return tuple(sorted(result, key=repr))


def label_shape(shape):
    counter = iter(range(1000))

    def visit(t):
        return next(counter) if t is None else (visit(t[0]), visit(t[1]))

    return visit(shape)


def incidence_matrix(shape):
    """Construct actual edge derivatives directly, not from D/E messages."""
    children = []

    def visit(t):
        if t is None:
            return None
        i = len(children)
        children.append(None)
        left, right = visit(t[0]), visit(t[1])
        children[i] = (left, right)
        return i

    visit(shape)
    m = len(children)
    row = [0] * m
    row[0] = 2
    for child in children[0]:
        if child is not None:
            row[child] -= 1
    rows = [row]
    for i, kids in enumerate(children):
        if i == 0:
            continue
        for child in kids:
            row = [0] * m
            row[i] = 1
            if child is not None:
                row[child] -= 1
            rows.append(row)
    return sp.Matrix(rows)


def determinant_checks():
    count, scaling = 0, 0
    for n in range(2, 11):
        for shape in shapes(n):
            tree = label_shape(shape)
            a = incidence_matrix(shape)
            expected = 4 * shape_messages(tree[0])[0] * shape_messages(tree[1])[0]
            assert a.shape == (2 * n - 3, n - 1)
            assert a.rank() == n - 1
            assert (a.T * a).det() == expected > 0
            r = [sp.Rational(i + 2, i + 1) for i in range(n - 1)]
            b = a * sp.diag(*r)
            assert (b.T * b).det() == expected * sp.prod(r) ** 2
            count += 1
            scaling += 1
    balanced = ((None, None), (None, None))
    caterpillar = (((None, None), None), None)
    assert (incidence_matrix(balanced).T * incidence_matrix(balanced)).det() == 16
    assert (incidence_matrix(caterpillar).T * incidence_matrix(caterpillar)).det() == 20
    return count, scaling


def make_model(n, rng):
    tree = label_shape(rng.choice(shapes(n)))
    times = {}

    def visit(t):
        c = leaves(t)
        if not isinstance(t, tuple):
            times[c] = Q(0)
        else:
            x, y = visit(t[0]), visit(t[1])
            times[c] = max(x, y) + Q(rng.randrange(1, 6), 2)
        return times[c]

    visit(tree)
    mutation = {c: Q(rng.randrange(1, 6), rng.randrange(1, 4)) for c in times}
    coalescence = {c: Q(rng.randrange(1, 5), rng.randrange(1, 4)) for c in times}
    return SpeciesModel(tree, times, mutation, coalescence)


def legal_gene(model, sample_species, rng):
    active = {frozenset([x]): x for x in sample_species}
    times = {}
    boundaries = sorted(set(model.times.values()))
    boundaries.append(boundaries[-1] + len(active) + 1)
    for start, end in zip(boundaries, boundaries[1:]):
        j = 0
        while len(active) > 1:
            candidates = []
            groups = defaultdict(list)
            for cluster in active:
                pop = model.population({sample_species[x] for x in cluster}, (start + end) / 2)
                groups[pop].append(cluster)
            for group in groups.values():
                for a in range(len(group)):
                    for b in range(a + 1, len(group)):
                        candidates.append((group[a], group[b]))
            if not candidates:
                break
            if end <= model.times[model.root] and rng.random() < 0.35:
                break
            a, b = rng.choice(candidates)
            j += 1
            t = start + (end - start) * Q(j, len(sample_species) + 1)
            tree = (active.pop(a), active.pop(b))
            cluster = a | b
            active[cluster] = tree
            times[cluster] = t
    assert len(active) == 1
    return next(iter(active.values())), times


def sweep_hazard(tree, times, model, samples):
    """Second hazard oracle: update an explicit live lineage set."""
    order, children, _, root = gene_nodes(tree)
    active = {frozenset([x]) for x in samples}
    grid = sorted({Q(0), *times.values(), *(
        t for t in model.times.values() if t < times[root])})
    at = {t: c for c, t in times.items()}
    hazard, prefactor = Q(0), Q(1)
    for a, b in zip(grid, grid[1:]):
        midpoint = (a + b) / 2
        groups = Counter(model.population({samples[x] for x in c}, midpoint) for c in active)
        hazard += (b - a) * sum(Q(k * (k - 1), 2) * model.coalescence[p]
                               for p, k in groups.items())
        if b in at:
            c = at[b]
            u, v = children[c]
            assert u in active and v in active
            pu = model.population({samples[x] for x in u}, b)
            pv = model.population({samples[x] for x in v}, b)
            assert pu == pv
            active.remove(u)
            active.remove(v)
            active.add(c)
            prefactor *= model.coalescence[pu]
    assert active == {root}
    return prefactor, hazard


def edge_vector(graph):
    pairs = {}
    for a, neighbors in graph.items():
        for b, length in neighbors.items():
            key = tuple(sorted((tuple(sorted(a)), tuple(sorted(b)))))
            pairs[key] = length
    return [pairs[k] for k in sorted(pairs)]


def genealogy_checks():
    rng = random.Random(938192)
    roundtrips = multi = derivative = 0
    for species_count in range(2, 8):
        for rep in range(28):
            model = make_model(species_count, rng)
            samples = {f"s{x}_0": x for x in range(species_count)}
            if rep % 3 == 0:
                samples.update({f"s{x}_1": x for x in range(min(species_count, 2))})
                multi += 1
            tree, times = legal_gene(model, samples, rng)
            graph = weighted_unrooted(tree, times, model, samples)
            result = unrooted_density_certificate(graph, model, samples)
            assert result["times"] == times
            assert set(gene_nodes(result["tree"])[0]) == set(gene_nodes(tree)[0])
            prefactor, hazard = sweep_hazard(tree, times, model, samples)
            assert (result["prefactor"], result["hazard"]) == (prefactor, hazard)
            roundtrips += 1
            if rep < 8:
                grid = sorted(set(times.values()) | set(model.times.values()))
                epsilon = min(b - a for a, b in zip(grid, grid[1:])) / 10
                before = edge_vector(graph)
                columns = []
                for c in gene_nodes(tree)[0]:
                    perturbed = dict(times)
                    perturbed[c] += epsilon
                    after = edge_vector(weighted_unrooted(tree, perturbed, model, samples))
                    columns.append([(y - x) / epsilon for x, y in zip(before, after)])
                b = sp.Matrix(columns).T
                assert (b.T * b).det() == result["jacobian_squared"]
                derivative += 1
    return roundtrips, multi, derivative


def normalization_checks():
    x, y = sp.symbols("x y", positive=True)
    per_topology = sp.integrate(sp.exp(-3 * x - y), (y, 0, sp.oo), (x, 0, sp.oo))
    assert per_topology == sp.Rational(1, 3)
    assert 3 * per_topology == 1
    # In original time coordinates, each rooted topology has density above.
    # Suppressed metric area contributes J=2*sqrt(2)*r^2, so f/J normalizes.
    for r in (sp.Rational(1, 2), sp.Integer(1), sp.Rational(5, 3)):
        jac = 2 * sp.sqrt(2) * r ** 2
        g = sp.exp(-3 * x - y) / jac
        assert sp.integrate(g * jac, (y, 0, sp.oo), (x, 0, sp.oo)) == per_topology
    return 3


def main():
    gram, scaled = determinant_checks()
    recovered, multi, derivatives = genealogy_checks()
    normalized = normalization_checks()
    result = {
        "status": "passed",
        "unlabelled_shapes_n2_through_n10": gram,
        "exact_column_scaled_gram_determinants": scaled,
        "exact_species_model_roundtrips": recovered,
        "multiple_samples_roundtrips": multi,
        "independent_event_hazard_comparisons": recovered,
        "integrated_rate_finite_difference_gram_checks": derivatives,
        "three_tip_density_normalizations": normalized,
        "lean_compiled": False,
        "kernel_verified": False,
    }
    path = Path(__file__).with_name("results.json")
    path.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
