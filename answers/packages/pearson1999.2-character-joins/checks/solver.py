"""Exact ranked character-based joins at prescribed split distances."""

from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import product
from json import dumps, loads
from math import prod
from pathlib import Path


@dataclass(frozen=True)
class Characters:
    """One nonempty state mask per tip and pattern."""

    masks: tuple
    weights: tuple
    size: int

    @classmethod
    def from_rows(cls, rows, alphabet, weights=None):
        if len(rows) < 3 or len({len(row) for row in rows}) != 1:
            raise ValueError("Supply at least three equally long rows")
        if not alphabet or len(set(alphabet)) != len(alphabet) or "?" in alphabet:
            raise ValueError("Alphabet letters must be distinct and exclude '?'")
        n_sites = len(rows[0])
        weights = (1,) * n_sites if weights is None else tuple(weights)
        if len(weights) != n_sites or any(type(w) is not int or w < 0 for w in weights):
            raise ValueError("Supply a nonnegative integer weight per site pattern")
        encoding = {letter: 1 << i for i, letter in enumerate(alphabet)}
        encoding["?"] = (1 << len(alphabet)) - 1
        try:
            masks = tuple(tuple(encoding[c] for c in row) for row in rows)
        except KeyError as error:
            raise ValueError(f"Letter outside the alphabet: {error.args[0]}") from error
        return cls(masks, weights, len(alphabet))


def reference_splits(tree, leaf_count):
    """Split sides away from outgroup 0, represented by leaf masks."""
    clades = set()

    def visit(subtree):
        if type(subtree) is int:
            if not 1 <= subtree < leaf_count:
                raise ValueError("Reference leaves must be labelled 1 through n-1")
            return 1 << (subtree - 1)
        if not isinstance(subtree, (list, tuple)) or len(subtree) != 2:
            raise ValueError("Reference must be a binary subtree on nonoutgroup leaves")
        left, right = (visit(child) for child in subtree)
        if left & right:
            raise ValueError("Duplicate reference leaf")
        mask = left | right
        clades.add(mask)
        return mask

    full = visit(tree)
    if full != (1 << (leaf_count - 1)) - 1:
        raise ValueError("Reference must include all nonoutgroup leaves")
    clades.remove(full)
    return clades


@dataclass(frozen=True)
class Entry:
    value: int | Fraction
    topology: str
    realization: str


def retain(table, entry, width, maximize):
    def rank(item):
        return (-item.value if maximize else item.value, item.topology, item.realization)

    old = table.get(entry.topology)
    if old is not None and rank(old) <= rank(entry):
        return
    table[entry.topology] = entry
    if len(table) > width:
        del table[max(table.values(), key=rank).topology]


def splits(mask):
    smallest = mask & -mask
    left = (mask - 1) & mask
    while left:
        if left & smallest:
            yield left, mask ^ left
        left = (left - 1) & mask


class Parsimony:
    maximize = False

    def __init__(self, chars):
        self.chars = chars

    def singleton(self, tip):
        return self.chars.masks[tip], 0

    def joins(self, left, right):
        intersection = tuple(a & b for a, b in zip(left, right, strict=True))
        signature = tuple(overlap or (a | b) for a, b, overlap in zip(left, right, intersection, strict=True))
        cost = sum(w for overlap, w in zip(intersection, self.chars.weights, strict=True) if not overlap)
        yield signature, cost, None

    @staticmethod
    def compose(value_left, value_right, local):
        return value_left + value_right + local

    def finish(self, signature, entry):
        attach = next(self.joins(signature, self.chars.masks[0]))[1]
        tree = f"(0,{entry.topology})"
        return Entry(entry.value + attach, tree, tree)


def parsimony_margin(first, second, weights):
    """Worst attachment-cost difference beyond the internal score difference."""
    return sum(w for a, b, w in zip(first, second, weights, strict=True) if b & ~a)


class GridLikelihood:
    maximize = True

    def __init__(self, chars, matrices, root):
        self.chars = chars
        self.matrices = tuple(tuple(tuple(map(Fraction, row)) for row in matrix) for matrix in matrices)
        self.root = tuple(map(Fraction, root))
        if len(self.root) != chars.size or min(self.root, default=0) <= 0 or sum(self.root) != 1:
            raise ValueError("Root probabilities must be positive and sum to one")
        if not self.matrices or any(
            len(matrix) != chars.size or any(len(row) != chars.size or min(row, default=0) <= 0 or sum(row) != 1
                                            for row in matrix)
            for matrix in self.matrices
        ):
            raise ValueError("Supply a nonempty library of positive stochastic matrices")
        self._joins = lru_cache(maxsize=None)(self._uncached_joins)

    def singleton(self, tip):
        patterns = tuple(tuple(Fraction(int(bool(mask & (1 << j)))) for j in range(self.chars.size))
                         for mask in self.chars.masks[tip])
        return patterns, Fraction(1)

    def transfer(self, vector, matrix_index):
        return tuple(sum(a * b for a, b in zip(row, vector, strict=True)) for row in self.matrices[matrix_index])

    def _uncached_joins(self, left, right):
        transfers_left = [tuple(self.transfer(row, i) for row in left) for i in range(len(self.matrices))]
        transfers_right = [tuple(self.transfer(row, i) for row in right) for i in range(len(self.matrices))]
        result = []
        for i, j in product(range(len(self.matrices)), repeat=2):
            raw = tuple(tuple(x * y for x, y in zip(a, b, strict=True))
                        for a, b in zip(transfers_left[i], transfers_right[j], strict=True))
            maxima = tuple(max(vector) for vector in raw)
            shape = tuple(tuple(value / norm for value in vector) for vector, norm in zip(raw, maxima, strict=True))
            local = prod((z ** w for z, w in zip(maxima, self.chars.weights, strict=True)), start=Fraction(1))
            result.append((shape, local, (i, j)))
        return tuple(result)

    def joins(self, left, right):
        return self._joins(left, right)

    @staticmethod
    def compose(value_left, value_right, local):
        return value_left * value_right * local

    def finish(self, signature, entry):
        best = None
        for index in range(len(self.matrices)):
            terms = []
            for vector, allowed, weight in zip(signature, self.chars.masks[0], self.chars.weights, strict=True):
                transformed = self.transfer(vector, index)
                root_term = sum(self.root[j] * transformed[j] for j in range(self.chars.size) if allowed & (1 << j))
                terms.append(root_term ** weight)
            value = entry.value * prod(terms)
            if best is None or value > best[0]:
                best = value, index
        tree = f"(0,{entry.topology})"
        realization = f"(0,{entry.realization}:{best[1]})"
        return Entry(best[0], tree, realization)


def joined_entry(left, right, objective, local, decoration):
    topology = f"({left.topology},{right.topology})"
    value = objective.compose(left.value, right.value, local)
    if decoration is None:
        return Entry(value, topology, topology)
    i, j = decoration
    realized = f"({left.realization}:{i},{right.realization}:{j})"
    return Entry(value, topology, realized)


def ranked_joins(objective, width, reference=None, parsimony_dominance=False):
    """Keep the best width distinct topologies per signature and split count."""
    if type(width) is not int or width <= 0:
        raise ValueError("Number of requested candidates must be positive")
    if parsimony_dominance and (width != 1 or not isinstance(objective, Parsimony)):
        raise ValueError("Parsimony dominance is only available for the best score per distance")
    leaf_count = len(objective.chars.masks)
    full = (1 << (leaf_count - 1)) - 1
    ref = set() if reference is None else reference_splits(reference, leaf_count)
    table = {}
    attempted, stored, pruned = 0, 0, 0
    for mask in range(1, full + 1):
        buckets = {}
        if mask.bit_count() == 1:
            tip = mask.bit_length()
            signature, value = objective.singleton(tip)
            name = str(tip)
            buckets[signature, 0] = {name: Entry(value, name, name)}
        else:
            for left, right in splits(mask):
                for (lhs, left_shared), left_options in table[left].items():
                    for (rhs, right_shared), right_options in table[right].items():
                        shared = left_shared + right_shared + (mask in ref)
                        for signature, local, decoration in objective.joins(lhs, rhs):
                            bucket = buckets.setdefault((signature, shared), {})
                            for first, second in product(left_options.values(), right_options.values()):
                                candidate = joined_entry(first, second, objective, local, decoration)
                                retain(bucket, candidate, width, objective.maximize)
                                attempted += 1
        if parsimony_dominance:
            snapshots = [(key, next(iter(values.values()))) for key, values in buckets.items()]
            for (signature, shared), entry in snapshots:
                if any(shared == other_shared and
                       other.value + parsimony_margin(other_signature, signature, objective.chars.weights) < entry.value
                       for (other_signature, other_shared), other in snapshots):
                    del buckets[signature, shared]
                    pruned += 1
        table[mask] = buckets
        stored += sum(len(entries) for entries in buckets.values())
    by_distance = {}
    for (signature, shared), bucket in table[full].items():
        distance = 0 if reference is None else 2 * (leaf_count - 3 - shared)
        for partial in bucket.values():
            candidate = objective.finish(signature, partial)
            retain(by_distance.setdefault(distance, {}), candidate, width, objective.maximize)
    for distance, bucket in by_distance.items():
        by_distance[distance] = tuple(sorted(bucket.values(),
                                      key=lambda e: (-e.value if objective.maximize else e.value, e.topology)))
    return by_distance, {"joins": attempted, "stored": stored, "dominated": pruned}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path)
    parser.add_argument("--width", type=int, default=3)
    parser.add_argument("--likelihood", action="store_true")
    parser.add_argument("--parsimony-dominance", action="store_true")
    args = parser.parse_args()
    data = loads(args.instance.read_text())
    chars = Characters.from_rows(data["rows"], data["alphabet"], data.get("weights"))
    model = GridLikelihood(chars, data["matrices"], data["root"]) if args.likelihood else Parsimony(chars)
    ranked, statistics = ranked_joins(model, args.width, data.get("reference"), args.parsimony_dominance)
    by_distance = {d: [{"score": str(e.value), "topology": e.topology, "realization": e.realization} for e in trees]
                   for d, trees in sorted(ranked.items())}
    print(dumps({"rf_distance_bins": by_distance, **statistics}, indent=2))
