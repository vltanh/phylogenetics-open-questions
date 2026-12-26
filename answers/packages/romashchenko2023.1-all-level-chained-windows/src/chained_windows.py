#!/usr/bin/env python3
"""Exact all-level chained-window phylo-k-mer enumeration.

The public routine accepts columns of probabilities, not alignment strings.
Fractions ensure that ties and zero probabilities obey the paper's strict > rule.
No empirical biological accuracy or C++ IPK speed comparison is implied.
"""
from __future__ import annotations
import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass, asdict
from fractions import Fraction
import json
from pathlib import Path
from typing import Iterable

Interval = tuple[int, int]
Row = tuple[int, Fraction]

@dataclass
class Stats:
    intervals: int = 0
    interval_evaluations: int = 0
    unshared_calls: int = 0
    leaf_probes: int = 0
    product_probes: int = 0
    local_words: int = 0
    window_words: int = 0
    peak_cache_words: int = 0
    final_words: int = 0

def children(v: Interval) -> tuple[Interval, Interval]:
    j, h = v
    if h < 2:
        raise ValueError('a leaf has no children')
    a = h // 2
    return (j, a), (j + a, h - a)

def reachable(roots: Iterable[Interval]) -> set[Interval]:
    """Exactly the midpoint-recursion descendants, with structural sharing."""
    pending = list(roots)
    seen: set[Interval] = set()
    while pending:
        v = pending.pop()
        if v in seen:
            continue
        seen.add(v)
        if v[1] > 1:
            pending.extend(children(v))
    return seen

def active_prefix(rows: list[Row], threshold: Fraction) -> int:
    """Length of the strict-score prefix of a descending score-sorted cache."""
    lo, hi = 0, len(rows)
    while lo < hi:
        mid = (lo + hi) // 2
        if rows[mid][1] > threshold:
            lo = mid + 1
        else:
            hi = mid
    return lo

def product_join(left: list[Row], right: list[Row], threshold: Fraction,
                 base_power: int, stats: Stats) -> list[Row]:
    """Enumerate qualifying pairs without scanning the full Cartesian product."""
    a, b = active_prefix(left, threshold), active_prefix(right, threshold)
    result: list[Row] = []
    if not a or not b:
        return result
    # Both lists have descending scores. Reversing the loop roles is optional;
    # the spelling of the concatenation is preserved in both cases.
    if a <= b:
        for i in range(a):
            key_l, score_l = left[i]
            for j in range(b):
                key_r, score_r = right[j]
                stats.product_probes += 1
                score = score_l * score_r
                if score <= threshold:
                    break
                result.append((key_l * base_power + key_r, score))
    else:
        for j in range(b):
            key_r, score_r = right[j]
            for i in range(a):
                key_l, score_l = left[i]
                stats.product_probes += 1
                score = score_l * score_r
                if score <= threshold:
                    break
                result.append((key_l * base_power + key_r, score))
    return result

def enumerate_phylo_kmers(columns, k: int, epsilon, *, keep_windows=False,
                          trace=False, block_size: int | None = None):
    """Return max-score database, optional per-window records, statistics, audit.

    columns[j][a] is P[a,j].  Rational strings (e.g. '1/3') are accepted.
    k >= 1 and epsilon >= 0.  k > number of columns gives an empty result.
    Optional block_size is the number of consecutive root windows per block;
    it trades repeated evaluations across blocks for a smaller cache.
    """
    if not isinstance(k, int) or isinstance(k, bool) or k < 1:
        raise ValueError('k must be a positive integer')
    eps = Fraction(epsilon)
    if eps < 0:
        raise ValueError('epsilon must be nonnegative')
    p = [tuple(Fraction(x) for x in col) for col in columns]
    if not p:
        return {}, {}, Stats(), {}
    sigma = len(p[0])
    if not sigma or any(len(col) != sigma for col in p):
        raise ValueError('columns must have a common positive alphabet size')
    if any(any(x < 0 for x in col) or sum(col) != 1 for col in p):
        raise ValueError('every column must be a probability distribution')
    m = len(p)
    if k > m:
        return {}, {}, Stats(), {}
    count = m - k + 1
    if block_size is not None and (not isinstance(block_size, int) or block_size < 1):
        raise ValueError('block_size must be a positive integer')
    maxima = [max(col) for col in p]
    q = [tuple(x / z for x in col) for col, z in zip(p, maxima)]
    # Sliding products avoid denominators growing with the whole alignment.
    current_mass = Fraction(1)
    for z in maxima[:k]:
        current_mass *= z
    root_mass = {0: current_mass}
    for j in range(1, count):
        current_mass = current_mass / maxima[j-1] * maxima[j+k-1]
        root_mass[j] = current_mass
    powers = [sigma ** h for h in range(k+1)]
    stats, database, windows, audit = Stats(), {}, {}, {}
    width = block_size or count
    for first in range(0, count, width):
        roots = [(j, k) for j in range(first, min(first+width, count))]
        root_set = set(roots)
        nodes = reachable(roots)
        order = sorted(nodes, key=lambda v: (v[1], v[0]))
        demand = {r: eps / root_mass[r[0]] for r in roots}
        uses = Counter()
        parents = defaultdict(list)
        for v in order:
            if v[1] > 1:
                for c in children(v):
                    uses[c] += 1
                    parents[c].append(v)
        # Gather final parent minima in decreasing length. This is equivalent
        # to push-relaxing each child, and matches the formal downFill pass.
        for v in reversed(order):
            if v not in root_set:
                demand[v] = min(demand[p] for p in parents[v])
        cache: dict[Interval, list[Row]] = {}
        cached_words = 0
        stats.intervals += len(nodes)
        stats.unshared_calls += len(roots) * (2*k-1)
        for v in order:
            j, h = v
            stats.interval_evaluations += 1
            if h == 1:
                stats.leaf_probes += sigma
                rows = [(a, score) for a, score in enumerate(q[j]) if score > demand[v]]
            else:
                l, r = children(v)
                rows = product_join(cache[l], cache[r], demand[v], powers[r[1]], stats)
                for c in (l, r):
                    uses[c] -= 1
                    if uses[c] == 0:
                        cached_words -= len(cache[c])
                        del cache[c]
            stats.local_words += len(rows)
            if trace:
                audit[(first, v)] = {'threshold': demand[v], 'rows': dict(rows)}
            if v in root_set:
                stats.window_words += len(rows)
                raw = {word: score * root_mass[j] for word, score in rows}
                if keep_windows:
                    windows[j] = raw
                for word, score in raw.items():
                    if score > database.get(word, Fraction(-1)):
                        database[word] = score
            else:
                rows.sort(key=lambda row: (-row[1], row[0]))
                cache[v] = rows
                cached_words += len(rows)
                stats.peak_cache_words = max(stats.peak_cache_words, cached_words)
        assert not cache
    stats.final_words = len(database)
    return database, windows, stats, audit

def decode(key: int, k: int, alphabet: str) -> str:
    out = []
    for _ in range(k):
        key, a = divmod(key, len(alphabet))
        out.append(alphabet[a])
    return ''.join(reversed(out))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path, help='JSON: alphabet, columns, k, epsilon')
    parser.add_argument('--windows', action='store_true')
    parser.add_argument('--block-size', type=int)
    args = parser.parse_args()
    doc = json.loads(args.input.read_text())
    alphabet = doc.get('alphabet', 'ACGT')
    if len(set(alphabet)) != len(alphabet):
        raise ValueError('alphabet symbols must be distinct')
    if any(len(col) != len(alphabet) for col in doc['columns']):
        raise ValueError('alphabet and column widths disagree')
    db, windows, stats, _ = enumerate_phylo_kmers(
        doc['columns'], doc['k'], doc['epsilon'], keep_windows=args.windows,
        block_size=args.block_size)
    convert = lambda d: {decode(w, doc['k'], alphabet): str(s) for w, s in sorted(d.items())}
    result = {'database': convert(db), 'statistics': asdict(stats)}
    if args.windows:
        result['windows'] = {str(j): convert(v) for j, v in windows.items()}
    print(json.dumps(result, indent=2))

if __name__ == '__main__':
    main()
