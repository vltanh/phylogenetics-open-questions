"""Finite global/local evidence channels and exact COFFEE segment components."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations


@dataclass(frozen=True)
class Totals:
    global_support: Q
    local_support: Q
    length: Q

    def plus(self, other):
        return Totals(self.global_support + other.global_support, self.local_support + other.local_support,
                      self.length + other.length)

    def mix(self, t):
        return (1 - t) * self.global_support + t * self.local_support


ZERO = Totals(Q(0), Q(0), Q(0))


def pair_alignment(x, y, local, match=2, mismatch=-3, gap=2):
    """Needleman-Wunsch or Smith-Waterman with a linear gap cost."""
    if gap < 0:
        raise ValueError("Use a nonnegative gap cost")
    nx, ny = len(x), len(y)
    table = [[0] * (ny + 1) for _ in range(nx + 1)]
    trace = [[None] * (ny + 1) for _ in range(nx + 1)]
    if not local:
        for i in range(1, nx + 1):
            table[i][0], trace[i][0] = -i * gap, "X"
        for j in range(1, ny + 1):
            table[0][j], trace[0][j] = -j * gap, "Y"
    best, end = 0, (0, 0)
    for i in range(1, nx + 1):
        for j in range(1, ny + 1):
            diff = match if x[i - 1] == y[j - 1] else mismatch
            options = ((table[i - 1][j - 1] + diff, "M"),
                       (table[i - 1][j] - gap, "X"), (table[i][j - 1] - gap, "Y"))
            value, step = max(options, key=lambda item: item[0])
            if local and value <= 0:
                continue
            table[i][j], trace[i][j] = value, step
            if local and value > best:
                best, end = value, (i, j)
    i, j = end if local else (nx, ny)
    pairs = []
    while (step := trace[i][j]) is not None:
        if step == "M":
            pairs.append((i, j))
            i, j = i - 1, j - 1
        elif step == "X":
            i -= 1
        else:
            j -= 1
    return tuple(reversed(pairs))


def normalized(records, nx, ny):
    """Marginals of a finite distribution over ordered partial matchings."""
    support = defaultdict(Q)
    total = Q(0)
    for evidence in records:
        mass = Q(evidence.get("mass", 1))
        if mass < 0:
            raise ValueError("Channel masses must be nonnegative")
        total += mass
        prev_a = prev_b = 0
        for a, b in evidence["matches"]:
            if type(a) is not int or type(b) is not int or not prev_a < a <= nx or not prev_b < b <= ny:
                raise ValueError("Library matches must strictly increase and use valid one-based residues")
            support[a, b] += mass
            prev_a, prev_b = a, b
    if total <= 0:
        raise ValueError("Each library channel requires positive total mass")
    return {key: mass / total for key, mass in support.items() if mass}


@dataclass(frozen=True)
class PairEvidence:
    rows: tuple[int, int]
    weight: Q
    global_support: dict
    local_support: dict

    def contribution(self, a, b):
        w = self.weight
        if not (a or b):
            return ZERO
        return Totals(w * self.global_support.get((a, b), 0),
                      w * self.local_support.get((a, b), 0), w)


def build_library(raw, labels, words):
    keyed = {}
    row_index = {label: i for i, label in enumerate(labels)}
    for record in raw:
        x, y = record["rows"]
        i, j = row_index[x], row_index[y]
        if not i < j or (i, j) in keyed:
            raise ValueError("Give each row pair once, in the input row order")
        keyed[i, j] = record
    result = []
    for i, j in combinations(range(len(labels)), 2):
        source = keyed.get((i, j), {})
        weight = Q(source.get("weight", 1))
        if weight < 0:
            raise ValueError("Pair weights must be nonnegative")
        channels = []
        for name, local in (("global", False), ("local", True)):
            records = source.get(name)
            if records is None:
                records = [{"mass": 1, "matches": pair_alignment(words[i], words[j], local)}]
            channels.append(normalized(records, len(words[i]), len(words[j])))
        result.append(PairEvidence((i, j), weight, *channels))
    return tuple(result)


def column_totals(columns, evidence):
    scores = ZERO
    for c in columns:
        for pair in evidence:
            i, j = pair.rows
            scores = scores.plus(pair.contribution(c[i], c[j]))
    return scores


@dataclass(frozen=True)
class Segment:
    labels: tuple[str, ...]
    words: tuple[str, ...]
    columns: tuple
    left: tuple
    right: tuple
    fixed_before: tuple
    fixed_after: tuple
    previous: tuple
    baseline: Totals
    cells: tuple
    library: tuple[PairEvidence, ...]

    def checked_matches(self, pairs):
        previous_x = previous_y = -1
        for x, y in pairs:
            if (type(x) is not int or type(y) is not int
                    or not previous_x < x < len(self.left)
                    or not previous_y < y < len(self.right)):
                raise ValueError("Profile matches must strictly increase and stay inside both profiles")
            yield x, y
            previous_x, previous_y = x, y

    def components(self, pairs):
        added = ZERO
        for x, y in self.checked_matches(pairs):
            added = added.plus(self.cells[x][y])
        base = self.baseline
        return Totals(base.global_support + added.global_support, base.local_support + added.local_support,
                      base.length - added.length)

    def alignment(self, pairs):
        i = j = 0
        merged = []
        for a, b in self.checked_matches(pairs):
            merged.extend(self.left[i:a])
            merged.extend(self.right[j:b])
            merged.append(tuple(x or y for x, y in zip(self.left[a], self.right[b])))
            i, j = a + 1, b + 1
        merged.extend(self.left[i:])
        merged.extend(self.right[j:])
        return self.fixed_before + tuple(merged) + self.fixed_after

    def render(self, pairs):
        rows = zip(*self.alignment(pairs))
        return {name: "".join(seq[k - 1] if k else "-" for k in row)
                for name, seq, row in zip(self.labels, self.words, rows)}


def read_segment(spec):
    labels = tuple(spec["rows"])
    aligned = tuple(spec["rows"].values())
    words = tuple(row.replace("-", "") for row in aligned)
    if len(labels) < 2 or len({len(row) for row in aligned}) != 1 or not all(words):
        raise ValueError("Provide at least two equal-width aligned rows with nonempty ungapped sequences")
    start, stop = spec.get("window", (0, len(aligned[0])))
    if type(start) is not int or type(stop) is not int or not 0 <= start < stop <= len(aligned[0]):
        raise ValueError("Specify a nonempty half-open window in the alignment")
    group = frozenset(spec["left"])
    if not group or not group < set(labels):
        raise ValueError("Choose a nonempty proper subset of the input row names for the left profile")
    in_left = tuple(name in group for name in labels)
    matrix = []
    for row in aligned:
        residue_coordinates = iter(range(1, len(row) + 1))
        matrix.append(tuple(next(residue_coordinates) if c != "-" else 0 for c in row))
    original = tuple(zip(*matrix))
    if any(not any(c) for c in original):
        raise ValueError("The supplied alignment cannot contain an all-gap column")
    left, right, previous = [], [], []
    for col in original[start:stop]:
        lcol = tuple(p if side else 0 for side, p in zip(in_left, col))
        rcol = tuple(p if not side else 0 for side, p in zip(in_left, col))
        if any(lcol) and any(rcol):
            previous.append((len(left), len(right)))
        if any(lcol):
            left.append(lcol)
        if any(rcol):
            right.append(rcol)
    library = build_library(spec.get("library", ()), labels, words)
    before, after = original[:start], original[stop:]
    baseline = column_totals((*before, *after, *left, *right), library)
    if not baseline.length:
        raise ValueError("The COFFEE denominator requires a positive pair weight")
    crossing = tuple(row for row in library if in_left[row.rows[0]] != in_left[row.rows[1]])

    def additions(a, b):
        result = ZERO
        for evidence in crossing:
            i, j = evidence.rows
            p, q = (a[i] or b[i]), (a[j] or b[j])
            if p and q:
                result = result.plus(evidence.contribution(p, q))
        return result

    cells = tuple(tuple(additions(a, b) for b in right) for a in left)
    return Segment(labels, words, original, tuple(left), tuple(right), before, after,
                   tuple(previous), baseline, cells, library)
