#!/usr/bin/env python3
"""Exact nearby-matrix phylo-k-mer updates from a reusable anchor index.

Uses only the Python standard library. Scores are Fractions, thresholds are
strict, and each window occurrence is retained before maximum aggregation.
The anchor remains fixed: update() does not silently rebuild or re-anchor it.
"""
from dataclasses import dataclass, asdict
from fractions import Fraction as F
import argparse
import json


def matrix(columns):
    rows = tuple(tuple(F(x) for x in c) for c in columns)
    if not rows:
        return rows
    sigma = len(rows[0])
    if sigma == 0 or any(len(c) != sigma or min(c) < 0 or sum(c) != 1 for c in rows):
        raise ValueError("columns must be probability distributions of one common positive size")
    return rows


def suffix_products(maxima):
    out = [F(1)] * (len(maxima) + 1)
    for i in range(len(maxima) - 1, -1, -1):
        out[i] = maxima[i] * out[i + 1]
    return out


def decode(code, length, sigma):
    result = [0] * length
    for i in range(length - 1, -1, -1):
        code, result[i] = divmod(code, sigma)
    return tuple(result)


@dataclass(frozen=True)
class Block:
    code: int
    depth: int
    prefix_score: F
    bound: F


@dataclass
class WindowIndex:
    positives: dict
    frontier: tuple
    construction_probes: int


@dataclass
class Stats:
    changed_windows: int = 0
    unchanged_windows: int = 0
    old_occurrences_rescored: int = 0
    old_occurrences_removed: int = 0
    ratio_factors: int = 0
    frontier_blocks: int = 0
    risky_blocks: int = 0
    frontier_binary_comparisons: int = 0
    common_search_probes: int = 0
    born_search_probes: int = 0
    common_entrants: int = 0
    born_entrants: int = 0
    aggregation_baseline_probes: int = 0


def build_window(p, epsilon):
    """Ordinary exact prefix enumeration, retaining the rejected frontier."""
    k, sigma = len(p), len(p[0])
    suffix = suffix_products([max(c) for c in p])
    stack = [(0, 0, F(1))]
    positives, frontier, probes = {}, [], 0
    while stack:
        depth, code, probability = stack.pop()
        probes += 1
        bound = probability * suffix[depth]
        if bound <= epsilon:
            frontier.append(Block(code, depth, probability, bound))
        elif depth == k:
            positives[code] = probability
        else:
            for a in range(sigma - 1, -1, -1):
                stack.append((depth + 1, code * sigma + a, probability * p[depth][a]))
    frontier.sort(key=lambda b: b.bound, reverse=True)
    return WindowIndex(positives, tuple(frontier), probes)


def risky_prefix(frontier, ratio, epsilon, stats):
    """Length of the strictly risky prefix; equality is safely excluded."""
    lo, hi = 0, len(frontier)
    while lo < hi:
        mid = (lo + hi) // 2
        stats.frontier_binary_comparisons += 1
        if ratio * frontier[mid].bound > epsilon:
            lo = mid + 1
        else:
            hi = mid
    return lo


def update_window(index, p, q, epsilon, changed, powers, stats):
    k, sigma = len(p), len(p[0])
    stats.frontier_blocks += len(index.frontier)
    common = tuple(tuple(qi[a] if pi[a] > 0 else F(0)
                         for a in range(sigma)) for pi, qi in zip(p, q))
    common_suffix = suffix_products([max(c) for c in common])
    all_suffix = suffix_products([max(c) for c in q])
    born_suffix = [F(0)] * (k + 1)
    ratio = F(1)
    for i in range(k - 1, -1, -1):
        common_max = max(common[i])
        born_max = max((q[i][a] for a in range(sigma) if p[i][a] == 0), default=F(0))
        born_suffix[i] = max(born_max * all_suffix[i + 1],
                             common_max * born_suffix[i + 1])
        ratio *= max(q[i][a] / p[i][a] for a in range(sigma) if p[i][a] > 0)

    def rescore(code, depth, old_score):
        value = old_score
        for i in changed:
            if i >= depth:
                break
            a = (code // powers[depth - 1 - i]) % sigma
            # Every queried old word/prefix here has strictly positive P score.
            value *= q[i][a] / p[i][a]
            stats.ratio_factors += 1
        return value

    result = {}
    for code, value in index.positives.items():
        stats.old_occurrences_rescored += 1
        value = rescore(code, k, value)
        if value > epsilon:
            result[code] = value
        else:
            stats.old_occurrences_removed += 1

    risk_count = risky_prefix(index.frontier, ratio, epsilon, stats)
    stats.risky_blocks += risk_count
    for block_index in range(risk_count):
        b = index.frontier[block_index]
        stack = [(b.depth, b.code, rescore(b.code, b.depth, b.prefix_score))]
        while stack:
            depth, code, value = stack.pop()
            stats.common_search_probes += 1
            if value * common_suffix[depth] <= epsilon:
                continue
            if depth == k:
                assert code not in index.positives and code not in result
                result[code] = value
                stats.common_entrants += 1
            else:
                for a in range(sigma - 1, -1, -1):
                    if p[depth][a] > 0:
                        stack.append((depth + 1, code * sigma + a, value * q[depth][a]))

    # Two states: no old-zero letter yet, or an old-zero letter already used.
    stack = [(0, 0, F(1), False)]
    while stack:
        depth, code, value, born = stack.pop()
        stats.born_search_probes += 1
        bound = value * (all_suffix[depth] if born else born_suffix[depth])
        if bound <= epsilon:
            continue
        if depth == k:
            assert born and code not in index.positives and code not in result
            result[code] = value
            stats.born_entrants += 1
        else:
            for a in range(sigma - 1, -1, -1):
                stack.append((depth + 1, code * sigma + a, value * q[depth][a],
                              born or p[depth][a] == 0))
    return result


class AnchorIndex:
    """An immutable probability anchor with occurrence and frontier indexes."""
    def __init__(self, columns, k, epsilon):
        self.columns = matrix(columns)
        self.k, self.epsilon = k, F(epsilon)
        if not isinstance(k, int) or isinstance(k, bool) or k < 1 or self.epsilon < 0:
            raise ValueError("k must be a positive integer and epsilon nonnegative")
        self.sigma = len(self.columns[0]) if self.columns else 1
        self.powers = []
        if k <= len(self.columns):
            self.powers = [1]
            for _ in range(k):
                self.powers.append(self.powers[-1] * self.sigma)
        self.windows = tuple(build_window(self.columns[j:j+k], self.epsilon)
                             for j in range(max(0, len(self.columns) - k + 1)))
        self.occurrences, self.database = {}, {}
        for j, window in enumerate(self.windows):
            for word, score in window.positives.items():
                self.occurrences.setdefault(word, []).append((score, j))
                self.database[word] = max(score, self.database.get(word, F(0)))
        for rows in self.occurrences.values():
            rows.sort(reverse=True)

    def update(self, columns, keep_windows=False):
        q = matrix(columns)
        if len(q) != len(self.columns) or (q and len(q[0]) != self.sigma):
            raise ValueError("target matrix must match the anchor dimensions")
        stats = Stats()
        changed_columns = [i for i, (a, b) in enumerate(zip(self.columns, q)) if a != b]
        changed_windows = set()
        for i in changed_columns:
            changed_windows.update(range(max(0, i - self.k + 1),
                                         min(i + 1, len(self.windows))))
        changed_column_set = set(changed_columns)
        stats.changed_windows = len(changed_windows)
        stats.unchanged_windows = len(self.windows) - len(changed_windows)
        windows = [w.positives for w in self.windows] if keep_windows else None
        touched, new_max = set(), {}
        for j in range(len(self.windows)):
            if j not in changed_windows:
                continue
            pwin, qwin = self.columns[j:j+self.k], q[j:j+self.k]
            changed = [i for i in range(self.k) if j+i in changed_column_set]
            result = update_window(self.windows[j], pwin, qwin, self.epsilon,
                                   changed, self.powers, stats)
            if keep_windows:
                windows[j] = result
            touched.update(self.windows[j].positives)
            touched.update(result)
            for word, score in result.items():
                new_max[word] = max(new_max.get(word, F(0)), score)

        database = self.database.copy()
        for word in touched:
            value = new_max.get(word, F(0))
            # Each skipped baseline occurrence belongs to a changed window.
            for score, j in self.occurrences.get(word, ()):
                stats.aggregation_baseline_probes += 1
                if j not in changed_windows:
                    value = max(value, score)
                    break
            if value > self.epsilon:
                database[word] = value
            else:
                database.pop(word, None)
        return database, windows, stats


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input", help="JSON with alphabet, anchor, targets, k and epsilon")
    ap.add_argument("--windows", action="store_true")
    args = ap.parse_args()
    data = json.load(open(args.input))
    anchor = AnchorIndex(data["anchor"], data["k"], data["epsilon"])
    alphabet = data.get("alphabet", list(range(anchor.sigma)))
    if len(alphabet) != anchor.sigma:
        raise ValueError("alphabet size differs from matrix columns")
    def rows(db):
        return [{"word": [alphabet[a] for a in decode(w, anchor.k, anchor.sigma)],
                 "score": str(s)} for w, s in sorted(db.items())]
    outputs = []
    for target in data["targets"]:
        db, wins, stats = anchor.update(target, args.windows)
        item = {"database": rows(db), "stats": asdict(stats)}
        if wins is not None:
            item["windows"] = [rows(w) for w in wins]
        outputs.append(item)
    print(json.dumps({"anchor_database": rows(anchor.database), "updates": outputs}, indent=2))


if __name__ == "__main__":
    main()
