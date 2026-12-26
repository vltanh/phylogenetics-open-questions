"""Exact QUANTA coefficients for incomplete multifurcating gene trees."""
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product


@dataclass
class Tree:
    children: tuple[tuple[int, ...], ...]
    taxa: dict[int, int]

    def layout(self):
        n = len(self.children)
        order = []
        leaves = []
        seen = set()
        stack = [0]
        while stack:
            v = stack.pop()
            if not 0 <= v < n or v in seen:
                raise ValueError("Expected a rooted tree with root 0.")
            seen.add(v)
            order.append(v)
            children = self.children[v]
            if not children:
                leaves.append(v)
            stack.extend(reversed(children))
        if len(seen) != n or set(self.taxa) != set(leaves) or len(set(self.taxa.values())) != len(leaves):
            raise ValueError("Every taxon must label a unique leaf.")
        indices = {leaf: i for i, leaf in enumerate(leaves)}
        lo, hi = [0] * n, [0] * n
        for v in reversed(order):
            children = self.children[v]
            if children:
                lo[v], hi[v] = lo[children[0]], hi[children[-1]]
            else:
                lo[v], hi[v] = indices[v], indices[v] + 1
        return order, leaves, lo, hi


def add(left, right):
    return tuple(a + b for a, b in zip(left, right))


def sub(left, right):
    return tuple(a - b for a, b in zip(left, right))


class Moments:
    """Mass vectors store total mass, singleton square mass and repeated-unit masses."""

    def __init__(self, repeated_units):
        self.repeat_index = dict(zip(repeated_units, range(2, 2 + len(repeated_units))))
        self.repeat_pairs = tuple(combinations(repeated_units, 2))
        offset = 1 + len(repeated_units)
        self.pair_index = {uv: offset + i for i, uv in enumerate(self.repeat_pairs)}
        self.empty_mass = (0,) * (2 + len(repeated_units))
        self.empty_coefficients = (0,) * (offset + len(self.repeat_pairs))

    def leaf_profile(self, unit, weight):
        profile = list(self.empty_mass)
        profile[0] = weight
        if unit in self.repeat_index:
            profile[self.repeat_index[unit]] = weight
        else:
            profile[1] = weight**2
        return tuple(profile)

    @staticmethod
    def distinct_pair_mass(profile):
        return (profile[0]**2 - profile[1] - sum(x**2 for x in profile[2:])) / 2

    def coeffs(self, profile):
        total = profile[0]
        return (
            self.distinct_pair_mass(profile),
            *(profile[i] * (total - profile[i]) for i in self.repeat_index.values()),
            *(profile[self.repeat_index[u]] * profile[self.repeat_index[v]]
              for u, v in self.repeat_pairs),
        )

    def slot(self, unit):
        index = self.repeat_index.get(unit)
        return None if index is None else index - 1

    def evaluate(self, vector, u, v):
        result = vector[0]
        for unit in (u, v):
            slot = self.slot(unit)
            if slot is not None:
                result -= vector[slot]
        pair_slot = self.pair_index.get(tuple(sorted((u, v))))
        if pair_slot is not None:
            result += vector[pair_slot]
        return result

    def evaluate_profile(self, profile, distinct_pair_mass, u, v):
        wu = profile[self.repeat_index[u]] if u in self.repeat_index else 0
        wv = profile[self.repeat_index[v]] if v in self.repeat_index else 0
        return distinct_pair_mass - wu * (profile[0] - wu) - wv * (profile[0] - wv) + wu * wv


def locus(tree, units, leaf_weights):
    """Return sibling, unresolved and total pair incidence, for this one tree."""
    order, leaves, lo, hi = tree.layout()
    unit_of = {v: units[tree.taxa[v]] for v in leaves}
    weight = {v: Fraction(leaf_weights.get(tree.taxa[v], 1)) for v in leaves}
    if any(w < 0 for w in weight.values()):
        raise ValueError("Leaf weights must be nonnegative.")
    multiplicity = Counter(unit_of.values())
    m = Moments(sorted(u for u, frequency in multiplicity.items() if frequency >= 2))
    profiles = [m.empty_mass for _ in order]
    summed = [m.empty_coefficients for _ in order]
    coefficients = [m.empty_coefficients for _ in order]
    for v in reversed(order):
        children = tree.children[v]
        if not children:
            profiles[v] = m.leaf_profile(unit_of[v], weight[v])
        for c in children:
            profiles[v] = add(profiles[v], profiles[c])
            summed[v] = add(summed[v], coefficients[c])
        coefficients[v] = m.coeffs(profiles[v])

    sibling_prefix = [m.empty_coefficients for _ in order]
    star_prefix = [m.empty_coefficients for _ in order]
    for v in order:
        for c in tree.children[v]:
            hang = sub(summed[v], coefficients[c])
            sibling_prefix[c] = add(sibling_prefix[v], hang)
            union = sub(profiles[v], profiles[c])
            star_prefix[c] = add(star_prefix[v], sub(m.coeffs(union), hang))

    sibling, unresolved = defaultdict(Fraction), defaultdict(Fraction)
    for v in order:
        outside = m.coeffs(sub(profiles[0], profiles[v]))
        all_hang = add(outside, summed[v])
        for c, d in combinations(tree.children[v], 2):
            union = sub(sub(profiles[0], profiles[c]), profiles[d])
            union_mass = m.distinct_pair_mass(union)
            slice_a = leaves[lo[c]:hi[c]]
            slice_b = leaves[lo[d]:hi[d]]
            for a, b in product(slice_a, slice_b):
                u, w = unit_of[a], unit_of[b]
                if u == w:
                    continue
                edge = tuple(sorted((u, w)))
                lift_a = m.evaluate(sibling_prefix[a], u, w) - m.evaluate(sibling_prefix[c], u, w)
                lift_b = m.evaluate(sibling_prefix[b], u, w) - m.evaluate(sibling_prefix[d], u, w)
                lca = m.evaluate(all_hang, u, w) - m.evaluate(coefficients[c], u, w) - m.evaluate(coefficients[d], u, w)
                star_a = m.evaluate(star_prefix[a], u, w) - m.evaluate(star_prefix[c], u, w)
                star_b = m.evaluate(star_prefix[b], u, w) - m.evaluate(star_prefix[d], u, w)
                star_lca = m.evaluate_profile(union, union_mass, u, w) - lca
                factor = weight[a] * weight[b]
                sibling[edge] += factor * (lift_a + lift_b + lca)
                unresolved[edge] += factor * (star_a + star_b + star_lca)

    mass = defaultdict(Fraction)
    for v in leaves:
        mass[unit_of[v]] += weight[v]
    total = {}
    square_mass = sum(w**2 for w in mass.values())
    for u, v in combinations(sorted(mass), 2):
        mu, mv = mass[u], mass[v]
        remaining = profiles[0][0] - mu - mv
        remaining_squares = square_mass - mu**2 - mv**2
        total[u, v] = mu * mv * (remaining**2 - remaining_squares) / 2
    return sibling, unresolved, total


def build(trees, units, leaf_weights, A, B):
    """Return exact upper-triangular QUBO; omitted entries are zero."""
    A, B = Fraction(A), Fraction(B)
    answer = defaultdict(Fraction)
    for tree, weight in trees:
        sibling, unresolved, total = locus(tree, units, leaf_weights)
        weight = Fraction(weight)
        for pair, total_mass in total.items():
            u, v = pair
            resolved = total_mass - unresolved[pair]
            within = sibling[pair]
            answer[pair] += weight * (-2*A*within + 2*B*(resolved - within))
            for unit in (u, v):
                answer[unit, unit] += weight * (A - 2*B) * resolved / 3
    return {pair: coeff for pair, coeff in answer.items() if coeff}
