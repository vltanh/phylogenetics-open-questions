"""Anchored four-profile PIP topology/realignment search with a profiled insertion rate."""

import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache, cmp_to_key
from itertools import product
import json
from math import factorial, prod
from pathlib import Path


ALPHABET = "ACGT"


@dataclass(frozen=True)
class Message:
    conditional: tuple
    # For a marked column this is its birth intensity below the node, per lambda/mu.
    # For a gap column this is the visible intensity of all internal births.
    intensity: Q

    @property
    def absent(self):
        return self.conditional[-1] == 1


def mean_alive(conditional):
    return sum(conditional[:-1]) / len(ALPHABET)


def combine(children):
    """Join subordinate PIP summaries; edge coordinates are (survival, JC decay)."""
    f = [Q(1)] * (len(ALPHABET) + 1)
    marked = [(s, child) for (s, _), child in children if not child.absent]
    intensity = Q(0)
    for (survival, decay), child in children:
        c = child.conditional
        mean = mean_alive(c)
        for a in range(len(ALPHABET)):
            f[a] *= survival * (decay * c[a] + (1 - decay) * mean) + (1 - survival) * c[-1]
        f[-1] *= c[-1]
        if not marked:
            intensity += child.intensity + (1 - survival) * (1 - mean)
    if len(marked) == 1:
        survival, child = marked[0]
        intensity = child.intensity + (1 - survival) * mean_alive(child.conditional)
    return Message(tuple(f), intensity)


def direct_summary(tree, column):
    if isinstance(tree, str):
        value = column.get(tree, "-")
        return Message(tuple(Q(a == value) for a in ALPHABET + "-"), Q(0))
    return combine(tuple((edge, direct_summary(child, column)) for edge, child in tree))


def whole_intensity(summary):
    average = mean_alive(summary.conditional)
    # The root atom separately contributes its stationary birth probability.
    return summary.intensity + (1 - average if summary.absent else average)


def leaves(tree):
    if isinstance(tree, str):
        return (tree,)
    return tuple(name for _, child in tree for name in leaves(child))


def parse_edge(raw):
    value = (Q(raw), Q(raw)) if isinstance(raw, (int, str, Q)) else tuple(Q(x) for x in raw)
    if len(value) != 2 or not 0 < value[0] <= 1 or not 0 < value[1] <= 1 or (value[0] == 1 and value[1] != 1):
        raise ValueError("Use edge factors in (0,1] and no JC decay on zero-length edges")
    return value


def parse_tree(raw):
    if isinstance(raw, str):
        return raw
    if not raw:
        raise ValueError("A subtree must have at least one child")
    return tuple((parse_edge(edge), parse_tree(child)) for edge, child in raw)


@dataclass(frozen=True)
class Result:
    weight: Q
    width: int
    placement: tuple

    def coefficient(self):
        return self.weight * Q(self.width**self.width, factorial(self.width))


def compare_value(first, second):
    """Compare exact values weight * phi(width) using rational enclosures of e^{-1}."""
    return compare_scaled(first.coefficient(), first.width, second.coefficient(), second.width)


def compare_scaled(ac, a_power, bc, b_power):
    if a_power == b_power or not ac or not bc:
        return (ac > bc) - (ac < bc)
    if a_power < b_power:
        return -compare_scaled(bc, b_power, ac, a_power)
    difference = a_power - b_power
    lower, upper = Q(0), Q(1)
    partial, term, k = Q(0), Q(1), 1
    while ac * lower**difference <= bc <= ac * upper**difference:
        k += 1
        term /= k
        partial += term if k % 2 == 0 else -term
        if k % 2:
            lower = partial
        else:
            upper = partial
    return 1 if ac * lower**difference > bc else -1


def ranked(results):
    return max(results, key=cmp_to_key(compare_value))


class Neighborhood:
    def __init__(self, arms, alignment, anchors=()):
        self.arms = arms
        self.alignment = alignment
        self.names = tuple(leaves(arm) for arm in arms)
        names = tuple(name for arm in self.names for name in arm)
        if len(arms) != 4 or len(set(names)) != len(names) or set(names) != set(alignment):
            raise ValueError("Supply four disjoint arms that partition the alignment rows")
        width, *others = map(len, alignment.values())
        if any(length != width for length in others):
            raise ValueError("Alignment rows must have one common width")
        if any(set(row) - set(ALPHABET + "-") for row in alignment.values()):
            raise ValueError("This implementation expects DNA residues and '-' gaps")
        if not width or any(not any(alignment[row][i] != "-" for row in names) for i in range(width)):
            raise ValueError("Supply at least one column and omit all-gap columns")
        if any(i < 0 or i >= width for i in anchors) or tuple(sorted(set(anchors))) != tuple(anchors):
            raise ValueError("Anchor indices must be unique, increasing and in range")
        self.columns = [[] for _ in arms]
        self.original = []
        for i in range(width):
            source = []
            for j, descendants in enumerate(self.names):
                residues = tuple(alignment[name][i] for name in descendants)
                if set(residues) == {"-"}:
                    source.append(-1)
                else:
                    source.append(len(self.columns[j]))
                    self.columns[j].append(residues)
            self.original.append(tuple(source))
        self.anchors = tuple(self.original[i] for i in anchors)
        if any(-1 in anchor for anchor in self.anchors):
            raise ValueError("A locked anchor must have a column in each arm")
        self.lengths = tuple(map(len, self.columns))
        self.summaries = []
        for arm, descendants, profile in zip(arms, self.names, self.columns):
            values = [direct_summary(arm, dict(zip(descendants, col))) for col in profile]
            self.summaries.append((tuple(values), direct_summary(arm, {})))
        self.starts, self.sizes = [], []
        start = (0,) * len(arms)
        for end in self.anchors + (self.lengths,):
            self.starts.append(start)
            self.sizes.append(tuple(b - a for a, b in zip(start, end)))
            start = tuple(b + 1 for b in end)
        self.minimum = len(anchors) + sum(map(max, self.sizes))
        self.maximum = len(anchors) + sum(map(sum, self.sizes))

    def render(self, placement):
        result = {name: [] for arm in self.names for name in arm}
        for column in placement:
            for j, i in enumerate(column):
                if i == -1:
                    residues = "-" * len(self.names[j])
                else:
                    residues = self.columns[j][i]
                for name, residue in zip(self.names[j], residues):
                    result[name].append(residue)
        return {name: "".join(chars) for name, chars in result.items()}

    def candidate(self, partner, stems, internal, counted=False):
        area, weight = self.scorer(partner, stems, internal)
        if not area:
            raise ValueError("PIP visible intensity must be positive")
        anchor_weight = prod(weight(anchor) for anchor in self.anchors)
        profiles = [self.block(start, size, weight, counted)
                    for start, size in zip(self.starts, self.sizes)]
        combined = {len(self.anchors): (anchor_weight, ())}
        for i, block in enumerate(profiles):
            updated = {}
            anchor = (self.anchors[i],) if i < len(self.anchors) else ()
            for old_width, (old_product, old_path) in combined.items():
                for new in block:
                    width = old_width + new.width
                    path = old_product * new.weight, old_path + new.placement + anchor
                    if width not in updated or path[0] > updated[width][0]:
                        updated[width] = path
            combined = updated
        return ranked(Result(mass, width, path) for width, (mass, path) in combined.items())

    def scorer(self, partner, stems, internal):
        if partner not in (1, 2, 3) or len(stems) != 4:
            raise ValueError("A local topology joins arm 0 to one other arm")
        left, right = (0, partner), tuple(i for i in (1, 2, 3) if i != partner)

        def summarize(parts):
            right_pair = combine(tuple((stems[i], parts[i]) for i in right))
            root = combine(tuple((stems[i], parts[i]) for i in left) + ((internal, right_pair),))
            return whole_intensity(root)

        area = summarize(tuple(gap for _, gap in self.summaries))

        @cache
        def weight(indices):
            return summarize(tuple(gap if i == -1 else values[i]
                                   for i, (values, gap) in zip(indices, self.summaries))) / area

        return area, weight

    @staticmethod
    def block(start, sizes, weight, counted):
        width = len(start)
        zero = (0,) * width
        moves = tuple(move for move in product((0, 1), repeat=width) if any(move))
        # Values store normalized product, true width, predecessor state/key, and marked column.
        table = {zero: {0: (Q(1), 0, None, None)}}
        for place in product(*(range(length + 1) for length in sizes)):
            if place == zero:
                continue
            current = {}
            for move in moves:
                if any(bit > i for bit, i in zip(move, place)):
                    continue
                old = tuple(i - bit for i, bit in zip(place, move))
                column = tuple(a + i - 1 if bit else -1 for a, i, bit in zip(start, place, move))
                col_weight = weight(column)
                for key, (mass, count, _, _) in table[old].items():
                    next_width = count + 1
                    target = next_width if counted else 0
                    new = mass * col_weight
                    prev = current.get(target)
                    if prev is None or (new, -next_width) > (prev[0], -prev[1]):
                        current[target] = (new, next_width, (old, key), column)
            table[place] = current
        outputs = []
        for key, (score, true_width, _, _) in table[sizes].items():
            current = (sizes, key)
            path = []
            while current is not None:
                place, lookup = current
                _, _, current, column = table[place][lookup]
                if column is not None:
                    path.append(column)
            outputs.append(Result(score, true_width, tuple(reversed(path))))
        return outputs


def local_search(neighborhood, options, incumbent, exact=False):
    start_partner, start_stems, start_internal = incumbent
    _, old_weight = neighborhood.scorer(start_partner, start_stems, start_internal)
    old = Result(prod(old_weight(c) for c in neighborhood.original),
                 len(neighborhood.original), tuple(neighborhood.original))
    best_option, best = incumbent, old
    exact_evaluated = 0
    unresolved = []
    for option in dict.fromkeys((incumbent, *options)):
        quick = neighborhood.candidate(*option)
        upper = Result(quick.weight, neighborhood.minimum, ())
        if compare_value(upper, best) <= 0:
            continue
        if exact and compare_value(quick, upper):
            quick = neighborhood.candidate(*option, counted=True)
            exact_evaluated += 1
        elif not exact and compare_value(quick, upper):
            unresolved.append(upper)
        if compare_value(quick, best) > 0:
            best_option, best = option, quick
    decided = all(compare_value(bound, best) <= 0 for bound in unresolved)
    return best_option, best, old, exact_evaluated, decided


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("specification", type=Path)
    parser.add_argument("--exact", action="store_true", help="Resolve candidates with count-aware traceback")
    args = parser.parse_args()
    try:
        spec = json.loads(args.specification.read_text(), parse_float=Q)
        neighborhood = Neighborhood(tuple(parse_tree(tree) for tree in spec["arms"]),
                                    spec["alignment"], spec.get("anchors", ()))
        stems = tuple(map(parse_edge, spec["stems"]))
        baseline = (spec.get("partner", 1), stems, parse_edge(spec["central"]))
        options = tuple((j, stems, parse_edge(edge))
                        for j in (1, 2, 3) for edge in spec.get("central_grid", [spec["central"]]))
        picked, best, old, exact_evaluated, decided = local_search(neighborhood, options, baseline, args.exact)
        area, _ = neighborhood.scorer(*picked)
        result = {"partner": picked[0], "central": [str(value) for value in picked[2]],
                  "width": best.width, "strict_improvement": compare_value(best, old) > 0,
                  "profiled_insertion_to_deletion_rate": str(best.width / area),
                  "width_bounds": [neighborhood.minimum, neighborhood.maximum],
                  "certified_local_optimum": decided, "count_aware_passes": exact_evaluated,
                  "relative_likelihood_lower_bound": (neighborhood.minimum / neighborhood.maximum)**0.5,
                  "alignment": neighborhood.render(best.placement)}
    except (OSError, ValueError, KeyError, TypeError) as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
