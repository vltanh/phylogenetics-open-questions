"""Local-threshold star parsimony and exact minimum tolerances."""

import argparse
from collections import Counter
from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path


def bits(mask):
    while mask:
        low = mask & -mask
        yield low
        mask ^= low


@dataclass(frozen=True)
class Input:
    taxa: tuple[str, ...]
    patterns: tuple[tuple[int, ...], ...]
    weights: tuple[Q, ...]


def read_data(raw):
    if not isinstance(raw, Mapping):
        raise ValueError("Input must be an object with taxa and characters")
    names, characters = raw["taxa"], raw["characters"]
    if not isinstance(names, (list, tuple)) or not isinstance(characters, (list, tuple)):
        raise ValueError("Taxa and characters must be arrays")
    taxa = tuple(names)
    if len(taxa) < 3 or any(not isinstance(t, str) or not t for t in taxa) or len(set(taxa)) != len(taxa):
        raise ValueError("Use at least three distinct, nonempty taxon names")
    patterns = {}
    for char in characters:
        if not isinstance(char, Mapping):
            raise ValueError("Each character must be an object")
        weight = Q(char.get("weight", 1))
        states = char["states"]
        if not isinstance(states, (list, tuple)) or weight < 0 or len(states) != len(taxa):
            raise ValueError("Each character needs one state per taxon and nonnegative weight")
        encoding = {}
        masks = []
        for state in states:
            possibilities = state if isinstance(state, list) else [state]
            if not possibilities or any(type(x) not in (int, str) for x in possibilities):
                raise ValueError("An observation must be an integer, a string or a nonempty list of states")
            indices = {encoding.setdefault(x, len(encoding)) for x in possibilities}
            masks.append(sum(1 << i for i in indices))
        if weight:
            pattern = tuple(masks)
            patterns[pattern] = patterns.get(pattern, Q(0)) + weight
    return Input(taxa, tuple(patterns), tuple(patterns.values()))


@dataclass(frozen=True)
class Arm:
    members: int
    masks: tuple[int, ...]
    inside: Q
    children: tuple[int, int] | None


class Forests:
    def __init__(self, data):
        self.data = data
        self.all_taxa = (1 << len(data.taxa)) - 1
        self.arms = [Arm(1 << i, tuple(site[i] for site in data.patterns), Q(0), None)
                     for i in range(len(data.taxa))]
        self.merged = {}

    def join(self, i, j):
        edge = tuple(sorted((i, j)))
        if edge in self.merged:
            return self.merged[edge]
        left, right = self.arms[i], self.arms[j]
        masks, cost = [], left.inside + right.inside
        for a, b, w in zip(left.masks, right.masks, self.data.weights):
            overlap = a & b
            masks.append(overlap or a | b)
            if not overlap:
                cost += w
        index = len(self.arms)
        self.arms.append(Arm(left.members | right.members, tuple(masks), cost, edge))
        self.merged[edge] = index
        return index

    def star(self, forest):
        inside = sum((self.arms[t].inside for t in forest), Q(0))
        mode = []
        masks = (self.arms[t].masks for t in forest)
        for site, w in zip(zip(*masks), self.data.weights):
            count = Counter(state for mask in site for state in bits(mask))
            high = max(count.values())
            mode.append(sum(s for s, v in count.items() if v == high))
            inside += w * (len(forest) - high)
        return inside, tuple(mode)

    def gain(self, i, j, mode):
        return sum((w for a, b, best, w in
                    zip(self.arms[i].masks, self.arms[j].masks, mode, self.data.weights)
                    if a & b and best & ~(a | b)), Q(0))

    def split_key(self, forest):
        pending = list(forest)
        splits = set()
        while pending:
            node = self.arms[pending.pop()]
            other = self.all_taxa ^ node.members
            if node.members.bit_count() > 1 and other.bit_count() > 1:
                splits.add(min(node.members, other))
            if node.children is not None:
                pending.extend(node.children)
        return tuple(sorted(splits))

    def label_arm(self, arm):
        if self.arms[arm].children is None:
            return "'" + self.data.taxa[arm].replace("'", "''") + "'"
        return "(" + ",".join(sorted(self.label_arm(t) for t in self.arms[arm].children)) + ")"

    def species(self, masks):
        return [self.data.taxa[b.bit_length() - 1] for b in bits(masks)]

    def newick(self, forest):
        return "(" + ",".join(sorted(self.label_arm(t) for t in forest)) + ");"


def regret(best_score, trial_gain, best_gain, relative):
    gap = best_gain - trial_gain
    if not gap or not relative:
        return gap
    return gap / best_score if best_score else None


@dataclass(frozen=True)
class History:
    score: Q
    threshold: Q
    prior: tuple[int, ...] | None
    pair: tuple[int, int] | None


def run_search(data, cap, relative=False):
    """Keep the minimax threshold of each reachable forest, retaining a witness."""
    f = Forests(data)
    initial = tuple(range(len(data.taxa)))
    score, _ = f.star(initial)
    frontier = {initial: History(score, Q(0), None, None)}
    history = {}
    seen_by_level = []
    while frontier:
        seen_by_level.append(len(frontier))
        history.update(frontier)
        if len(next(iter(frontier))) == 3:
            break
        following = {}
        for parent, record in frontier.items():
            _, mode = f.star(parent)
            gains = [(i, j, f.gain(i, j, mode)) for i, j in combinations(parent, 2)]
            best_gain = max(gain for _, _, gain in gains)
            best_score = record.score - best_gain
            for i, j, gain in gains:
                extra = regret(best_score, gain, best_gain, relative)
                if extra is None:
                    continue
                need = max(record.threshold, extra)
                if cap is not None and need > cap:
                    continue
                u = f.join(i, j)
                child = tuple(sorted(t for t in (*parent, u) if t not in (i, j)))
                previous = following.get(child)
                if previous is None or need < previous.threshold:
                    following[child] = History(record.score - gain, need, parent, (i, j))
        frontier = following

    terminals = {}
    for forest, rec in frontier.items():
        key = f.split_key(forest)
        if key not in terminals or rec.threshold < frontier[terminals[key]].threshold:
            terminals[key] = forest
    return f, terminals, history, seen_by_level


def perfect_count(data):
    """Count all zero-tolerance outputs for compatible unambiguous binary data."""
    n = len(data.taxa)
    outgroup = 1 << (n - 1)
    full = (1 << n) - 1
    root = full ^ outgroup
    observed = set()
    score = Q(0)
    for site, weight in zip(data.patterns, data.weights):
        if any(mask.bit_count() != 1 for mask in site) or len(set(site)) > 2:
            return None
        if len(set(site)) == 2:
            score += weight
            cluster = sum(1 << i for i, mask in enumerate(site[:-1]) if mask != site[-1])
            observed.add(cluster)
    hierarchy = observed | {root} | set(bits(root))
    if any(a & b and a & b != a and a & b != b for a, b in combinations(hierarchy, 2)):
        return None
    counts = Counter()
    for a in hierarchy - {root}:
        parent = min((b for b in hierarchy if a != b and a & b == a), key=int.bit_count)
        counts[parent] += 1
    number = 1
    for degree in counts.values():
        for odd in range(1, 2 * degree - 2, 2):
            number *= odd
    return score, number


def explain(f, history, end):
    result = []
    forest = end
    while history[forest].prior is not None:
        current = history[forest]
        i, j = current.pair
        result.append({"join": [f.species(f.arms[i].members), f.species(f.arms[j].members)],
                       "score": str(current.score)})
        forest = current.prior
    return list(reversed(result))


def execute(data, cap, relative, only_count):
    if cap is not None and cap < 0:
        raise ValueError("Tolerance must be nonnegative")
    if only_count:
        if cap != 0:
            raise ValueError("The counting shortcut applies to zero tolerance")
        result = perfect_count(data)
        if result is None:
            raise ValueError("The counting shortcut requires compatible unambiguous binary characters")
        score, count = result
        return {"minimum_score": str(score), "topologies_at_zero": count}
    f, terminal, history, levels = run_search(data, cap, relative)
    ordered = sorted(terminal.items(), key=lambda item: (history[item[1]].threshold,
                                                         history[item[1]].score, item[0]))
    return {"mode": "relative" if relative else "absolute",
            "cap": "all" if cap is None else str(cap), "forests_per_level": levels,
            "topologies": [{"score": str(history[t].score), "minimum_tolerance": str(history[t].threshold),
                            "splits": [f.species(s) for s in key], "tree": f.newick(t),
                            "witness": explain(f, history, t)} for key, t in ordered]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--tolerance", default="0", help="Exact nonnegative amount or 'all'")
    parser.add_argument("--relative", action="store_true")
    parser.add_argument("--count-only", action="store_true")
    args = parser.parse_args()
    try:
        data = read_data(json.loads(args.input.read_text(), parse_float=Q))
        cap = None if args.tolerance == "all" else Q(args.tolerance)
        result = execute(data, cap, args.relative, args.count_only)
    except (ValueError, TypeError, KeyError, ZeroDivisionError, OSError) as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
