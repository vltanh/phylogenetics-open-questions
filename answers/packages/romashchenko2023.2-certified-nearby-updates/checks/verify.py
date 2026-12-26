#!/usr/bin/env python3
"""Independent literal-product, frontier-partition and update checks."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from nearby_updates import AnchorIndex, decode


def encode(word, sigma):
    code = 0
    for a in word:
        code = code * sigma + a
    return code


def probability(columns, word):
    result = F(1)
    for c, a in zip(columns, word):
        result *= c[a]
    return result


def brute(columns, k, epsilon):
    windows, database = [], {}
    sigma = len(columns[0]) if columns else 1
    for j in range(max(0, len(columns) - k + 1)):
        values = {}
        for word in product(range(sigma), repeat=k):
            value = probability(columns[j:j+k], word)
            if value > epsilon:
                code = encode(word, sigma)
                values[code] = value
                database[code] = max(database.get(code, F(0)), value)
        windows.append(values)
    return database, windows


counts = dict(updates=0, anchor_partitions=0, retained_score_checks=0,
              support_birth_cases=0, maxima_switch_cases=0)


def verify_anchor(anchor):
    for j, index in enumerate(anchor.windows):
        universe = {encode(w, anchor.sigma) for w in product(range(anchor.sigma), repeat=anchor.k)}
        covered = set(index.positives)
        assert list(index.frontier) == sorted(index.frontier, key=lambda b: b.bound, reverse=True)
        for block in index.frontier:
            prefix = decode(block.code, block.depth, anchor.sigma)
            expanded = {encode(prefix + tail, anchor.sigma)
                        for tail in product(range(anchor.sigma), repeat=anchor.k-block.depth)}
            assert not covered & expanded
            covered.update(expanded)
            scores = [probability(anchor.columns[j:j+anchor.k], decode(w, anchor.k, anchor.sigma))
                      for w in expanded]
            assert max(scores) == block.bound <= anchor.epsilon
        assert covered == universe
        assert index.construction_probes <= 1 + anchor.sigma * anchor.k * len(index.positives)
        counts['anchor_partitions'] += 1


def verify_update(anchor, target):
    expected_db, expected_windows = brute(target, anchor.k, anchor.epsilon)
    actual_db, actual_windows, stats = anchor.update(target, keep_windows=True)
    assert actual_db == expected_db
    assert actual_windows == expected_windows
    assert stats.common_search_probes <= stats.risky_blocks + anchor.sigma*anchor.k*stats.common_entrants
    assert stats.born_search_probes <= stats.changed_windows + anchor.sigma*anchor.k*stats.born_entrants
    old_keys = [set(w.positives) for w in anchor.windows]
    births = 0
    for j, new in enumerate(expected_windows):
        for word in set(new) - old_keys[j]:
            if probability(anchor.columns[j:j+anchor.k], decode(word, anchor.k, anchor.sigma)) == 0:
                births += 1
        counts['retained_score_checks'] += len(set(new) & old_keys[j])
    assert births == stats.born_entrants
    if births:
        counts['support_birth_cases'] += 1
    for word in set(anchor.database) & set(expected_db):
        old_winner = max((s,j) for j,w in enumerate(anchor.windows)
                         if (s := w.positives.get(word)) is not None)[1]
        new_winner = max((s,j) for j,w in enumerate(expected_windows)
                         if (s := w.get(word)) is not None)[1]
        if old_winner != new_winner:
            counts['maxima_switch_cases'] += 1
            break
    counts['updates'] += 1


def main():
    choices = [(F(a,4), F(4-a,4)) for a in range(5)]
    thresholds = [F(0), F(1,16), F(1,4), F(1,2), F(1)]
    for m in (1,2):
        matrices = list(product(choices, repeat=m))
        for k in range(1,m+2):
            for epsilon in thresholds:
                for old in matrices:
                    anchor = AnchorIndex(old, k, epsilon)
                    verify_anchor(anchor)
                    for new in matrices:
                        verify_update(anchor, new)

    rng = random.Random(20261129)
    for trial in range(1500):
        sigma = rng.choice((1,2,2,3,4))
        m = rng.randrange(1,7)
        k = rng.randrange(1,min(m+2,6))
        def column():
            numerators = [rng.randrange(5) for _ in range(sigma)]
            if sum(numerators) == 0:
                numerators[0] = 1
            total = sum(numerators)
            return tuple(F(n,total) for n in numerators)
        old = tuple(column() for _ in range(m))
        new = tuple(c if rng.random() < .5 else column() for c in old)
        epsilon = rng.choice(thresholds + [F(1,100), F(1,1000)])
        anchor = AnchorIndex(old, k, epsilon)
        verify_anchor(anchor)
        verify_update(anchor, new)
        # One anchor may service many targets, in any order, without mutation.
        if trial % 10 == 0:
            verify_update(anchor, old)
            verify_update(anchor, new)

    assert AnchorIndex([], 100000, 0).update([])[0] == {}
    assert AnchorIndex([(1,0)], 100000, 0).update([(0,1)])[0] == {}
    stable = []
    for k in (16,32,64,128):
        old = [(F(3,4), F(1,4))] * k
        epsilon = F(3,4)**k / 6
        new = [(F(3,4)+F(1,1000000), F(1,4)-F(1,1000000))] + old[1:]
        anchor = AnchorIndex(old,k,epsilon)
        result, _, stats = anchor.update(new)
        assert len(anchor.database) == len(result) == k+1
        assert stats.risky_blocks == stats.common_entrants == stats.born_entrants == 0
        assert stats.common_search_probes == 0 and stats.born_search_probes == 1
        assert stats.ratio_factors == k+1
        assert len(anchor.windows[0].frontier) == k*(k-1)//2
        assert anchor.windows[0].construction_probes == 1+k*(k+1)
        stable.append(dict(k=k, old_words=k+1, frontier_blocks=len(anchor.windows[0].frontier),
                           cold_prefix_probes=anchor.windows[0].construction_probes,
                           risky_blocks=stats.risky_blocks, ratio_factors=stats.ratio_factors,
                           update_search_probes=stats.common_search_probes+stats.born_search_probes))

    exponential = []
    for k in (1,2,4,8,12,16):
        old = [(F(1,2),F(1,2))] * k
        delta = F(1,10**12)
        new = [(F(1,2)+delta,F(1,2)-delta)] + old[1:]
        anchor = AnchorIndex(old,k,F(1,2)**k)
        result, _, stats = anchor.update(new)
        assert not anchor.database and len(result) == 2**(k-1)
        assert stats.common_entrants == 2**(k-1) and stats.born_entrants == 0
        exponential.append(dict(k=k, max_entry_change=str(delta), entrants=len(result)))

    report = dict(checks=counts, stable_margin_family=stable, exponential_family=exponential)
    (ROOT/'checks/results.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))


if __name__ == '__main__':
    main()
