"""Independent exact checks using polygon vertices and binary flip convolution."""
from fractions import Fraction
from itertools import combinations, product
from math import prod

from finite_cfn import FLIPS, LEAVES, SITES, evaluate, graph, grids, trees4
from superquartet import traces

INITIAL = tuple("ABCDE")
VARIABLE = {tuple("ABCD"): 0, tuple("BCDE"): 1}
BOUNDS = (Fraction(1, 5), Fraction(3, 5))


def positive_box(quartet):
    if quartet in VARIABLE:
        return (Fraction(1, 2), 1, 1), (3, 1, 1)
    base = sum(ord(letter) * (i + 1) for i, label in enumerate(quartet) for letter in label)
    row = (1 + base % 4, 1 + base % 5, 1 + base % 7)
    return row, row


def merge_comparisons(state, chosen):
    coefficients = {pair: [0, 0, 0] for pair in combinations(state, 2)}
    for quartet in combinations(state, 4):
        a, b, c, d = quartet
        resolutions = (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c)))
        raw, _ = positive_box(quartet)
        for i, opposite_pairs in enumerate(resolutions):
            for pair in opposite_pairs:
                row = coefficients[pair]
                if quartet not in VARIABLE:
                    row[2] += Fraction(raw[i], sum(raw))
                elif i == 0:
                    row[VARIABLE[quartet]] += 1
                else:
                    row[VARIABLE[quartet]] -= Fraction(1, 2)
                    row[2] += Fraction(1, 2)
    for rival, rhs in coefficients.items():
        if chosen != rival:
            yield tuple(a-b for a, b in zip(coefficients[chosen], rhs, strict=True)), rival < chosen


def polygon_feasible(rows):
    lo, hi = BOUNDS
    rectangle = ((1, 0, -lo), (-1, 0, hi), (0, 1, -lo), (0, -1, hi))
    boundaries = set(rectangle) | {line for line, _ in rows}
    for a, b, c in boundaries:
        if a == b == 0 and c < 0:
            return False
    strict = {line for line, is_strict in rows if is_strict}
    witnessed = set()
    for (a, b, c), (d, e, f) in combinations(boundaries, 2):
        determinant = a*e - b*d
        if not determinant:
            continue
        x, y = Fraction(b*f-c*e, determinant), Fraction(c*d-a*f, determinant)
        if lo <= x <= hi and lo <= y <= hi and all(i*x + j*y + k >= 0 for i, j, k in boundaries):
            witnessed.update(line for line in strict if line[0]*x + line[1]*y + line[2] > 0)
            if strict <= witnessed:
                return True
    return False


def feasible_histories(state, prefix=(), rows=()):
    if len(state) == 3:
        yield prefix
        return
    for pair in combinations(state, 2):
        checks = (*rows, *merge_comparisons(state, pair))
        if polygon_feasible(checks):
            label = "(" + ",".join(pair) + ")"
            following = tuple(sorted((set(state) - set(pair)) | {label}))
            yield from feasible_histories(following, (*prefix, (state, pair)), checks)


def edge_masks(edges, leaves):
    adjacent = {}
    for a, b in edges:
        adjacent.setdefault(a, []).append(b)
        adjacent.setdefault(b, []).append(a)
    bits = {leaf: 1 << i for i, leaf in enumerate(leaves[1:])}
    masks = {}

    def descendants(node, parent):
        side = bits.get(node, 0)
        for child in adjacent[node]:
            if child == parent:
                continue
            subset = descendants(child, node)
            masks[frozenset((node, child))] = subset
            side |= subset
        return side

    descendants(leaves[0], None)
    return tuple(masks[frozenset(edge)] for edge in edges)


def encode(pattern):
    return sum((value ^ pattern[0]) << i for i, value in enumerate(pattern[1:]))


def flip_profile(edges, leaves, observations):
    masks = edge_masks(edges, leaves)
    support = 1 << (len(leaves) - 1)
    best = 0
    for rates in product(FLIPS, repeat=len(edges)):
        mass = [1] + [0] * (support - 1)
        for mask, flip in zip(masks, rates, strict=True):
            mass = [(16 - flip) * mass[b] + flip * mass[b ^ mask] for b in range(support)]
        best = max(best, prod(mass[b] ** count for b, count in observations))
    return best


def check_profiles():
    weights = (1, 1, 0, 1, 2, 1, 2, 1, 0, 0, 0, 0, 1, 0, 2, 0)
    scored = tuple((pattern, count) for pattern, count in zip(SITES, weights, strict=True) if count)
    quartet, full = evaluate(weights, *grids())
    whole = tuple((encode(pattern), count) for pattern, count in scored)
    assert all(value == flip_profile(graph(cherries), LEAVES, whole) for cherries, value in full.items())
    for leaves, rows in quartet.items():
        observed = tuple((encode(tuple(pattern[i] for i in leaves)), count) for pattern, count in scored)
        assert all(rows[split] == flip_profile(edges, leaves, observed) for split, edges in trees4(leaves))


if __name__ == "__main__":
    reference = set(feasible_histories(INITIAL))
    assert len(reference) > 1
    assert reference == set(traces(INITIAL, positive_box))
    check_profiles()
    print("PASS: two-coordinate exact polygon oracle and independent CFN flip profiles")
