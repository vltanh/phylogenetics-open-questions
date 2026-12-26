"""Reference K2P counts for fixed profile columns and shared bootstrap attempts."""

from itertools import combinations
from math import inf, log


BASES = "ACGT"


def encode(row):
    """One bit plane per base. A gap makes all four bits zero."""
    masks = {base: bytearray((len(row) + 7) // 8) for base in BASES}
    for k, symbol in enumerate(reversed(row)):
        if symbol in masks:
            masks[symbol][k // 8] |= 1 << (k % 8)
        elif symbol != "-":
            raise ValueError("rows must use A, C, G, T or a gap")
    return tuple(int.from_bytes(mask, "little") for mask in masks.values())


def encode_weights(weights):
    """Nonnegative integer weights as masks, one mask per binary digit."""
    if any(not isinstance(x, int) or x < 0 for x in weights):
        raise ValueError("weights must be nonnegative integers")
    planes = []
    for b in range(max(weights, default=0).bit_length()):
        packed = bytearray((len(weights) + 7) // 8)
        for k, x in enumerate(reversed(weights)):
            if (x >> b) & 1:
                packed[k // 8] |= 1 << (k % 8)
        planes.append(int.from_bytes(packed, "little"))
    return tuple(planes)


def weighted_intersection(mask, planes):
    return sum((mask & plane).bit_count() << b for b, plane in enumerate(planes))


def pair_counts(left, right, planes):
    """Comparable sites, transitions, and transversions, in that order."""
    a, c, g, t = left
    x, y, z, w = right
    comparable = (a | c | g | t) & (x | y | z | w)
    same = (a & x) | (c & y) | (g & z) | (t & w)
    transition = (a & z) | (g & x) | (c & w) | (t & y)
    transversion = comparable & ~(same | transition)
    return tuple(weighted_intersection(mask, planes)
                 for mask in (comparable, transition, transversion))


def k2p(counts, cap=inf):
    """Kimura two-parameter distance with an explicit saturation fallback."""
    sites, transitions, transversions = counts
    if sites == 0:
        raise ValueError("K2P needs at least one comparable site")
    first = sites - 2 * transitions - transversions
    second = sites - 2 * transversions
    if first <= 0 or second <= 0:
        return cap
    return -0.5 * log(first / sites) - 0.25 * log(second / sites)


class DistanceCache:
    """Build reference counts for immutable canonical columns and attempt vectors.

    The caller maps the query to the same columns, for example with a profile
    HMM. Reference row indices and taxonomic constraints remain separate from
    sequence-class indices. Row pairs that were precomputed are returned even
    when different taxon labels have the same sequence.
    """

    def __init__(self, references, schedules):
        if not references or not references[0]:
            raise ValueError("provide at least one nonempty reference")
        self.width = len(references[0])
        if any(len(row) != self.width for row in references):
            raise ValueError("reference rows must have the same width")
        if any(len(w) != self.width for w in schedules):
            raise ValueError("weights must cover the canonical columns")
        group = {row: k for k, row in enumerate(dict.fromkeys(references))}
        self.labels = tuple(group[row] for row in references)
        self.encoded = [encode(row) for row in group]
        self.planes = [encode_weights(w) for w in schedules]
        self.tables = [
            {
                (i, j): pair_counts(left, self.encoded[j], planes)
                for i, left in enumerate(self.encoded)
                for j in range(i, len(self.encoded))
            }
            for planes in self.planes
        ]

    def count_table(self, attempt, references, query):
        """Triangular count table for the selected labels and one query."""
        if len(query) != self.width:
            raise ValueError("query must be mapped to the canonical columns")
        if not 0 <= attempt < len(self.planes):
            raise ValueError("attempt is not in the cache")
        if any(not 0 <= label < len(self.labels) for label in references):
            raise ValueError("reference index is not in the cache")
        groups = [self.labels[label] for label in references]
        if len(set(references)) != len(references):
            raise ValueError("candidate labels must be distinct")
        query_planes = encode(query)
        query_counts = {
            group: pair_counts(self.encoded[group], query_planes, self.planes[attempt])
            for group in dict.fromkeys(groups)
        }
        table = {
            (i, j): self.tables[attempt][tuple(sorted((groups[i], groups[j])))]
            for i, j in combinations(range(len(groups)), 2)
        }
        table.update({(i, len(groups)): query_counts[group]
                      for i, group in enumerate(groups)})
        return table

    def choose_attempt(self, attempts, references, query, minimum_overlap=20):
        """Return the first admissible attempt, or None after exhausting it."""
        if minimum_overlap <= 0:
            raise ValueError("minimum overlap must be positive")
        for attempt in attempts:
            table = self.count_table(attempt, references, query)
            if all(counts[0] >= minimum_overlap for counts in table.values()):
                return attempt, table
        return None
