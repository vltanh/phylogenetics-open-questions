"""Merge fixed profiles using complete local alignment bundles."""

from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
import json
from pathlib import Path


@dataclass(frozen=True)
class Run:
    x: int
    y: int
    length: int

    @property
    def last_x(self):
        return self.x + self.length - 1

    @property
    def shift(self):
        return self.y - self.x


@dataclass(frozen=True)
class Bundle:
    label: str
    runs: tuple[Run, ...]
    weight: Q


def maximal_runs(pairs):
    result = []
    for x, y in pairs:
        if result:
            prev = result[-1]
            if x <= prev.last_x or y <= prev.y + prev.length - 1:
                raise ValueError("Pairs must increase strictly in both profile coordinates")
            if x == prev.last_x + 1 and y == prev.y + prev.length:
                result[-1] = Run(prev.x, prev.y, prev.length + 1)
                continue
        result.append(Run(x, y, 1))
    if not result:
        raise ValueError("A bundle must require at least one crossing pair")
    return tuple(result)


class PrefixBest:
    """Fenwick maximum over compressed right endpoints."""

    def __init__(self, length):
        self.entries = [None] * (length + 1)

    def add(self, index, record):
        index += 1
        while index < len(self.entries):
            current = self.entries[index]
            if current is None or current.score < record.score:
                self.entries[index] = record
            index += index & -index

    def best(self, count):
        best = None
        while count:
            current = self.entries[count]
            if current is not None and (best is None or best.score < current.score):
                best = current
            count -= count & -count
        return best


class RunStarts:
    """Set start score, add to a prefix of active starts, and retain the best start."""

    def __init__(self, length):
        self.size = 1 << (length - 1).bit_length()
        self.winner = [None] * (2 * self.size)
        self.lazy = [Q(0)] * (2 * self.size)

    def pull(self, node):
        left, right = self.winner[2 * node:2 * node + 2]
        if left is None:
            self.winner[node] = right
        elif right is None:
            self.winner[node] = left
        else:
            self.winner[node] = max(left, right)

    def apply(self, node, delta):
        value, index = self.winner[node]
        self.winner[node] = value + delta, index
        self.lazy[node] += delta

    def push(self, node):
        if self.lazy[node]:
            for child in (2 * node, 2 * node + 1):
                self.apply(child, self.lazy[node])
            self.lazy[node] = Q(0)

    def activate(self, index, value, node=1, low=0, high=None):
        if high is None:
            high = self.size
        if high - low == 1:
            self.winner[node] = value, index
            return
        self.push(node)
        mid = (low + high) // 2
        if index < mid:
            self.activate(index, value, 2 * node, low, mid)
        else:
            self.activate(index, value, 2 * node + 1, mid, high)
        self.pull(node)

    def increase_prefix(self, count, delta, node=1, low=0, high=None):
        if high is None:
            high = self.size
        if high <= count:
            self.apply(node, delta)
            return
        self.push(node)
        mid = (low + high) // 2
        self.increase_prefix(count, delta, 2 * node, low, mid)
        if mid < count:
            self.increase_prefix(count, delta, 2 * node + 1, mid, high)
        self.pull(node)


@dataclass(eq=False, frozen=True)
class Trace:
    score: Q
    run: Run
    earlier: "Trace | None"


def exact_diagonals(weighted_runs):
    """Maximize the total weight of complete consecutive-diagonal requirements."""
    weighted_runs = tuple((run, weight) for run, weight in weighted_runs if weight > 0)
    if not weighted_runs:
        return Q(0), ()
    positions = defaultdict(set)
    endings = defaultdict(lambda: defaultdict(list))
    end_right = set()
    for run, weight in weighted_runs:
        positions[run.shift].add(run.x)
        endings[run.last_x][run.shift].append((run.x, weight))
        end_right.add(run.last_x + run.shift)
    end_right = sorted(end_right)
    best = PrefixBest(len(end_right))
    trees = {}
    activations = defaultdict(list)
    for shift, starts in positions.items():
        locations = sorted(starts)
        trees[shift] = (RunStarts(len(locations)), locations, [None] * len(locations))
        for index, x in enumerate(locations):
            activations[x].append((shift, index))

    for x in sorted(activations.keys() | endings.keys()):
        for shift, index in activations.get(x, ()):
            tree, _, history = trees[shift]
            previous = best.best(bisect_left(end_right, x + shift))
            history[index] = previous
            tree.activate(index, previous.score if previous is not None else Q(0))
        for shift, increments in endings.get(x, {}).items():
            tree, locations, history = trees[shift]
            for start, weight in increments:
                tree.increase_prefix(bisect_right(locations, start), weight)
            value, winner = tree.winner[1]
            first = locations[winner]
            run = Run(first, first + shift, x - first + 1)
            best.add(bisect_left(end_right, x + shift), Trace(value, run, history[winner]))

    optimum = best.best(len(end_right))
    trace, reverse = optimum, []
    while trace is not None:
        reverse.append(trace.run)
        trace = trace.earlier
    merged = []
    for run in reversed(reverse):
        if merged and merged[-1].shift == run.shift and merged[-1].last_x + 1 == run.x:
            prev = merged[-1]
            merged[-1] = Run(prev.x, prev.y, prev.length + run.length)
        else:
            merged.append(run)
    return optimum.score, tuple(merged)


def rewards(bundles, alignment):
    starts = [run.x for run in alignment]

    def contains(requirement):
        index = bisect_right(starts, requirement.x) - 1
        if index < 0:
            return False
        realized = alignment[index]
        return realized.shift == requirement.shift and realized.last_x >= requirement.last_x

    kept = [bundle for bundle in bundles if all(contains(run) for run in bundle.runs)]
    return sum((bundle.weight for bundle in kept), Q(0)), [bundle.label for bundle in kept]


def solve(bundles):
    """Return a compatible merge, exact reward, and a relaxed upper bound."""
    pieces = []
    for bundle in bundles:
        length = sum(run.length for run in bundle.runs)
        pieces.extend((run, bundle.weight * run.length / length) for run in bundle.runs)
    upper, relaxed = exact_diagonals(pieces)
    score, kept = rewards(bundles, relaxed)
    if score == upper:
        return score, upper, relaxed, kept
    _, contiguous = exact_diagonals((b.runs[0], b.weight) for b in bundles if len(b.runs) == 1)
    strongest = max(bundles, key=lambda b: b.weight).runs
    chosen = relaxed
    for alignment in (contiguous, strongest):
        candidate, labels = rewards(bundles, alignment)
        if candidate > score:
            score, chosen, kept = candidate, alignment, labels
    return score, upper, chosen, kept


def index_profile(profile):
    if not profile:
        raise ValueError("Each profile must contain at least one row")
    width = len(next(iter(profile.values())))
    if any(len(row) != width for row in profile.values()):
        raise ValueError("Every row of a profile must have the same aligned width")
    if any(all(row[k] == "-" for row in profile.values()) for k in range(width)):
        raise ValueError("A profile cannot contain an all-gap column")
    return width, {name: [i for i, c in enumerate(text, 1) if c != "-"]
                   for name, text in profile.items()}


def project_columns(columns, left, right):
    previous = [0, 0]
    pairs = []
    for column in columns:
        sides = [set(), set()]
        if not column:
            raise ValueError("A local column cannot be empty")
        for name, position in column.items():
            if name in left:
                side, coords = 0, left[name]
            elif name in right:
                side, coords = 1, right[name]
            else:
                raise ValueError(f"Unknown profile row {name}")
            if type(position) is not int or not 1 <= position <= len(coords):
                raise ValueError(f"Invalid residue number in {name}")
            sides[side].add(coords[position - 1])
        if any(len(side) > 1 for side in sides):
            raise ValueError("A local column splits across existing columns of a child profile")
        projected = [next(iter(side)) if side else None for side in sides]
        for side, coord in enumerate(projected):
            if coord is not None:
                if coord <= previous[side]:
                    raise ValueError("A local alignment must respect both profile orders")
                previous[side] = coord
        if all(coord is not None for coord in projected):
            pairs.append(tuple(projected))
    return maximal_runs(pairs)


def merged_rows(left, right, lengths, runs):
    names = tuple(left) + tuple(right)
    result = {name: [] for name in names}
    at_x = at_y = 1

    def append(x, y, size):
        if size:
            for profile, first in ((left, x), (right, y)):
                for name, row in profile.items():
                    result[name].append("-" * size if first is None else row[first - 1:first - 1 + size])

    for run in runs:
        append(at_x, None, run.x - at_x)
        append(None, at_y, run.y - at_y)
        append(run.x, run.y, run.length)
        at_x, at_y = run.x + run.length, run.y + run.length
    append(at_x, None, lengths[0] - at_x + 1)
    append(None, at_y, lengths[1] - at_y + 1)
    return {name: "".join(parts) for name, parts in result.items()}


def execute(spec):
    profiles = spec.get("profiles")
    if profiles is None:
        lengths = tuple(spec["shape"])
        if len(lengths) != 2 or any(type(n) is not int or n < 0 for n in lengths):
            raise ValueError("The shape must give two nonnegative column counts")
    else:
        left, right = profiles
        if set(left) & set(right):
            raise ValueError("The fixed profiles must have distinct row names")
        nx, lx = index_profile(left)
        ny, ry = index_profile(right)
        lengths = nx, ny

    bundles, known = [], set()
    for raw in spec["bundles"]:
        label, weight = raw["id"], Q(raw["weight"])
        if label in known or weight < 0:
            raise ValueError("Use unique bundle IDs and nonnegative weights")
        known.add(label)
        if "columns" in raw:
            if profiles is None:
                raise ValueError("Local residue columns require input profiles")
            runs = project_columns(raw["columns"], lx, ry)
        elif "run" in raw:
            x, y, length = raw["run"]
            if any(type(k) is not int or k <= 0 for k in (x, y, length)):
                raise ValueError("A run must give two positive starts and a positive length")
            runs = (Run(x, y, length),)
        else:
            pairs = raw["pairs"]
            if any(type(x) is not int or type(y) is not int or min(x, y) <= 0 for x, y in pairs):
                raise ValueError("Use positive, one-based coordinates for profile pairs")
            runs = maximal_runs(pairs)
        final = runs[-1]
        if final.last_x > lengths[0] or final.last_x + final.shift > lengths[1]:
            raise ValueError("Motif extends beyond an input profile")
        bundles.append(Bundle(label, runs, weight))
    lower, upper, runs, kept = solve(bundles)
    report = {"lower": str(lower), "upper": str(upper), "optimal": lower == upper,
              "matched_runs": [[run.x, run.y, run.length] for run in runs], "kept_bundles": kept}
    if profiles is not None:
        report["alignment"] = merged_rows(left, right, lengths, runs)
    return report


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    try:
        spec = json.loads(args.input.read_text(), parse_float=Q)
        report = execute(spec)
    except (ValueError, KeyError, TypeError, OSError, ZeroDivisionError) as error:
        parser.error(str(error))
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
