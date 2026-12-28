"""Check the sparse spine, rational likelihoods and padded comparison bounds."""

from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations, product
from random import Random
import json


def spine(choices):
    tail = "R"
    for index, choice in reversed(list(enumerate(choices))):
        a = ((index, "a", 0), (index, "a", 1))
        b = ((index, "b", 0), (index, "b", 1))
        if choice == "A":
            tail = a, (b, tail)
        elif choice == "B":
            tail = b, (a, tail)
        else:
            tail = (a, b), tail
    return "L", tail


def is_leaf(node):
    return isinstance(node, str) or len(node) == 3


def sparse_column(active):
    observed = {"L": 0, "R": 1}
    for index, a, b in active:
        for leaf in range(2):
            observed[index, "a", leaf] = a
            observed[index, "b", leaf] = b
    return observed


def fitch(tree, observed):
    if is_leaf(tree):
        return ({observed[tree]} if tree in observed else {0, 1}), 0
    (left, a), (right, b) = (fitch(child, observed) for child in tree)
    common = left & right
    return (common, a + b) if common else (left | right, a + b + 1)


def nodes(tree):
    if is_leaf(tree):
        return set([tree])
    return set.union(*(nodes(child) for child in tree))


def count_edges(tree):
    if is_leaf(tree):
        return 0
    return len(tree) + sum(count_edges(child) for child in tree)


def score(tree, alignment):
    return sum(fitch(tree, column)[1] for column in alignment)


def normalized(tree, observed, r, probabilities):
    def partial(node, path):
        if is_leaf(node):
            return [int(node not in observed or observed[node] == x) for x in range(r)]
        left, right = [partial(child, path + (i,)) for i, child in enumerate(node)]
        result = []
        for x in range(r):
            left_q = probabilities(path + (0,))
            right_q = probabilities(path + (1,))
            a = sum(left[y] * (left_q if x != y else 1 - (r - 1) * left_q) for y in range(r))
            b = sum(right[y] * (right_q if x != y else 1 - (r - 1) * right_q) for y in range(r))
            result.append(a * b)
        return result

    return sum(partial(tree, ()))


def brute_normalized(tree, observed, r, probabilities):
    edges, fixed, fresh = [], {}, []

    def visit(node, path):
        if is_leaf(node) and node in observed:
            fixed[path] = observed[node]
        else:
            fresh.append(path)
        if not is_leaf(node):
            for i, child in enumerate(node):
                child_path = path + (i,)
                edges.append((path, child_path))
                visit(child, child_path)

    visit(tree, ())
    result = 0
    for colors in product(range(r), repeat=len(fresh)):
        assignment = fixed | dict(zip(fresh, colors, strict=True))
        probability = 1
        for parent, child in edges:
            q = probabilities(child)
            probability *= q if assignment[parent] != assignment[child] else 1 - (r - 1) * q
        result += probability
    return result


def graph_checks():
    count = 0
    for n in range(1, 5):
        possible = list(combinations(range(n), 2))
        for presence in product((0, 1), repeat=len(possible)):
            edges = [e for e, present in zip(possible, presence, strict=True) if present]
            alignment = [sparse_column([(i, 1, 0)]) for i in range(n)]
            alignment += [sparse_column([(i, 0, 1), (j, 0, 1)]) for i, j in edges]
            independent = max(sum(bits) for bits in product((0, 1), repeat=n)
                              if all(not (bits[i] and bits[j]) for i, j in edges))
            best = float("inf")
            baseline = 2 * n + 2 * len(edges)
            for choices in product("ABC", repeat=n):
                candidate = score(spine(choices), alignment)
                selected = {i for i, r in enumerate(choices) if r == "B"}
                penalized = sum(choices[i] != "A" and choices[j] != "A" for i, j in edges)
                assert candidate == baseline - len(selected) + penalized
                extracted = selected - {i for i, j in edges if i in selected and j in selected}
                assert all(not (i in extracted and j in extracted) for i, j in edges)
                assert len(extracted) >= baseline - candidate
                best = min(best, candidate)
                count += 1
            assert best == baseline - independent
    return count


def exact_likelihood_checks():
    count = 0
    trees = ((("a", "b"), ("c", "d")), (("a", "c"), ("b", "d")), (("a", "d"), ("b", "c")))
    rng = Random(1998)
    for r in (2, 4):
        for tree in trees:
            for states in product((0, 1, None), repeat=4):
                obs = {taxon: state for taxon, state in zip("abcd", states, strict=True) if state is not None}
                if not obs:
                    continue
                values = {p: Fraction(rng.randrange(6), 6 * r)
                          for p in [(0,), (1,), (0, 0), (0, 1), (1, 0), (1, 1)]}
                if len(obs) >= 2:
                    assert normalized(tree, obs, r, values.get) == brute_normalized(tree, obs, r, values.get)
                    count += 1
                b = count_edges(tree)
                eps = Fraction(1, 8 * r * b * (2 * r) ** b)
                short = normalized(tree, obs, r, lambda path: eps * (1 + len(path) % 2))
                k = fitch(tree, obs)[1]
                assert eps ** k / 2 <= short <= (2 * r) ** b * eps ** k
    return count


def padded_checks():
    rng = Random(409)
    checked = 0
    with localcontext() as ctx:
        ctx.prec = 95
        for r in (2, 4):
            for choice in product("ABC", repeat=2):
                tree = spine(choice)
                alignment = [sparse_column([(i, 1, 0)]) for i in range(2)]
                alignment.append(sparse_column([(0, 0, 1), (1, 0, 1)]))
                constant = dict.fromkeys(nodes(tree), 0)
                e = count_edges(tree)
                s = score(tree, alignment)
                m = max(e, len(alignment), r, 2)
                for exponent in (10, 20):
                    padding = m ** exponent
                    log_n = Decimal(padding + len(alignment)).ln()
                    eta = (6 + Decimal(exponent + 1).ln() / Decimal(2).ln()) / exponent

                    def lcost(parameters):
                        probability = normalized(tree, constant, r, parameters)
                        sites = tuple(normalized(tree, col, r, parameters) for col in alignment)
                        if not (probability > 0 and all(p > 0 for p in sites)):
                            return Decimal("Infinity")
                        return -padding * probability.ln() - sum(p.ln() for p in sites)

                    witness = Decimal(s) / (2 * (r - 1) * e * (padding + len(alignment)))
                    explicit_loss = lcost(lambda path: witness)
                    assert explicit_loss <= (1 + Decimal(5) / exponent) * s * log_n
                    for factors in (None, [rng.randrange(1, 20) for _ in range(e)]):
                        for multiplier in (Decimal("0.3"), Decimal(1), Decimal(30), Decimal(10) ** 40):
                            def edge_rates(path):
                                factor = 1 if factors is None else factors[sum(path) % e]
                                return min(Decimal(1) / r, witness * multiplier * factor)
                            assert lcost(edge_rates) >= (1 - eta) * s * log_n
                            checked += 1
    return checked


if __name__ == "__main__":
    print(json.dumps({
        "sparse_refinement_scores": graph_checks(),
        "exact_likelihood_pruning_comparisons": exact_likelihood_checks(),
        "arbitrary_padded_parameter_checks": padded_checks(),
    }, indent=2, sort_keys=True))
