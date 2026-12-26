"""Compare CAMUS budgets on full gene trees under the multispecies coalescent."""
import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
import csv
from functools import cache
from itertools import combinations, permutations
from math import comb, log, log1p, inf
from pathlib import Path
import random
import sys

from power import boundary

TAXA = 'ABCDEFGHIJKL'
LEAVES = tuple(1 << i for i in range(len(TAXA)))
FULL = sum(LEAVES)
GRAFTS = [LEAVES[i:i+4] for i in range(0, len(LEAVES), 4)]
TIMES = (100, 400, 1000)
TRIALS = [(k, g, j) for k, g in [(0, 0), (2, 1), (2, 2), (3, 1), (3, 2)]
          for j in range(32)]
METHODS = ('default', 'fixed', 'sequential')


def graft(taxa):
    a, b, c, d = taxa
    return (((a, b), c), d)


G, H, I = map(graft, GRAFTS)
BASE = ((G, H), I)
CHILDREN = {}
PARENT = {}


def index(t):
    if isinstance(t, int):
        return t
    a, b = map(index, t)
    CHILDREN[a+b] = (a, b)
    PARENT[a] = PARENT[b] = a+b
    return a+b


ROOT = index(BASE)
assert ROOT == FULL
BASE_CLUSTERS = frozenset(CHILDREN) - {FULL}
FOURS = [sum(q) for q in combinations(LEAVES, 4)]
M = len(FOURS)
B = 120*M  # 6M/alpha at alpha = 0.05
SPLITS = defaultdict(set)
for i, q in enumerate(FOURS):
    a, b, c, d = [leaf for leaf in LEAVES if q & leaf]
    lookup = {a+b: 0, c+d: 0, a+c: 1, b+d: 1, a+d: 2, b+c: 2}
    for mask in range(1, FULL):
        if mask & q in lookup:
            SPLITS[mask].add(3*i + lookup[mask & q])


def quartets(clades):
    return frozenset().union(*(SPLITS[c] for c in clades))


BASE_Q = quartets(BASE_CLUSTERS)
assert len(BASE_Q) == M
NONBASE = sorted(set(range(3*M)) - BASE_Q)


def ancestors(u):
    yield u
    while u != FULL:
        u = PARENT[u]
        yield u


def footprint(source, recipient):
    """Original vertices between the two subdivision points."""
    common = next(u for u in ancestors(source) if u & recipient == recipient)
    return frozenset(x for u in (source, recipient) for x in ancestors(PARENT[u])
                     if x & common == x)


def switch(edges):
    """Resolve all listed arcs toward the donor parent."""
    donors = defaultdict(list)
    for s, t in edges:
        donors[s].append(t)
    recipients = {t for s, t in edges}
    clades = set()

    def descend(node):
        bits = 0 if node in CHILDREN else node
        for child in CHILDREN.get(node, ()):
            if child not in recipients:
                part = descend(child)
                assert not bits & part
                bits |= part
        if 1 < bits.bit_count() < len(LEAVES):
            clades.add(bits)
        # On a shared edge the ancestral donor attaches nearer the child.
        for moved in sorted(donors[node], key=lambda t: not (node & t)):
            target = descend(moved)
            assert not bits & target
            bits |= target
            if 1 < bits.bit_count() < len(LEAVES):
                clades.add(bits)
        return bits

    assert descend(FULL) == FULL
    return frozenset(clades)


def additions():
    for source, target in permutations(sorted(PARENT), 2):
        if source & target == source:
            continue
        alt = switch([(source, target)])
        extra = quartets(alt) - BASE_Q
        if extra:
            yield (source, target), footprint(source, target), extra, alt - BASE_CLUSTERS


MOVES = list(additions())
EDGES = [x[0] for x in MOVES]


def extend(prefix, remaining):
    yield prefix
    for j, i in enumerate(remaining):
        left = [h for h in remaining[j+1:] if MOVES[i][1].isdisjoint(MOVES[h][1])]
        yield from extend(prefix+(i,), left)


@cache
def families():
    return list(extend((), list(range(len(MOVES)))))


def extras(family):
    return (frozenset().union(*(MOVES[i][2] for i in family)),
            frozenset().union(*(MOVES[i][3] for i in family)))


def validate():
    """Compare additive scores and clades against explicit parent choices."""
    for family in families():
        gain, clades = extras(family)
        assert sum(len(MOVES[i][2]) for i in family) == len(gain)
        assert len({q//3 for q in gain}) == len(gain)
        # Every subset of a compatible family occurs in the same enumeration.
        resolved = switch([EDGES[i] for i in family])
        assert resolved - BASE_CLUSTERS == clades
        assert quartets(resolved) - BASE_Q == gain


def population(lines, start, end, rng, history):
    while len(lines) > 1:
        n = len(lines)
        start -= log1p(-rng.random()) / comb(n, 2)
        if start >= end:
            break
        a = lines.pop(int(rng.random()*n))
        b = lines.pop(int(rng.random()*(n-1)))
        history[a+b] = (a, b)
        lines.append(a+b)
    return lines


def gene(k, g, rng):
    history = {}
    split = 3-log(10/3)
    def run(lines, start, end):
        return population(lines, start, end, rng, history)
    groups = []
    for j, (a, b, c, d) in enumerate(GRAFTS):
        if j < k and rng.random() < g:
            b, c = c, b
        first = run([a, b], split, 3)
        second = run(first + [c], 3, 4)
        groups.append(run(second + [d], 4, 5 if j < 2 else 6))
    left = run(groups[0]+groups[1], 5, 6)
    root = run(left+groups[2], 6, inf)
    assert root == [FULL]
    return history


def estimate(weights, cover):
    """Maximize weighted score, minimizing budget and then the displayed surplus."""
    gains = [sum(weights.get(q, 0) for q in move[2]) for move in MOVES]
    candidates = [i for i, g in enumerate(gains) if g]
    best = min(extend((), candidates), key=lambda f:
               (-sum(gains[i] for i in f), len(f), sum(len(MOVES[i][2]) for i in f), f))
    value = sum(gains[i] for i in best)
    if cover and value < len(weights):
        return None
    return best


def default(counts):
    weights = {}
    for j in range(0, len(counts), 3):
        a, b, c = sorted(range(j, j+3), key=lambda i: (-counts[i], i not in BASE_Q, i))
        if a not in BASE_Q:
            weights[a] = counts[a]
        if counts[b] > 3*counts[c] and b not in BASE_Q:
            weights[b] = counts[b]
    return weights


def evidence(horizon):
    """Largest competitor count allowing a crossing for each label count."""
    return [(3**j//B).bit_length()-1-j for j in range(horizon+1)]


def trial(case):
    k, fifths, rep = case
    seed = 14750000+TRIALS.index(case)
    rng = random.Random(seed)
    truth = tuple(sorted(EDGES.index((c, a)) for a, b, c, d in GRAFTS[:k]))
    true_q, true_c = extras(truth)
    limit = evidence(max(TIMES))
    counts = [0]*(3*M)
    seq = set()
    rows = []
    for n in range(1, max(TIMES)+1):
        sample = quartets(gene(k, fifths/5, rng))
        assert len(sample) == M
        for i in sample:
            counts[i] += 1
            if i in BASE_Q or i in seq:
                continue
            start = (i//3)*3
            rival = min(counts[start+(i+1)%3], counts[start+(i+2)%3])
            if rival <= limit[counts[i]]:
                seq.add(i)
        if n not in TIMES:
            continue
        threshold = boundary(n, B)
        fixed = {q for q in NONBASE if counts[q]-min(counts[(q//3)*3:(q//3)*3+3]) > threshold}
        for method, weights in zip(METHODS, (default(counts), dict.fromkeys(fixed, 1),
                                             dict.fromkeys(seq, 1)), strict=True):
            best = estimate(weights, method != 'default')
            row = [k, fifths, rep, seed, n, method, len(weights), len(set(weights)-true_q)]
            if best is None:
                row.extend(['infeasible', '', '', ''])
            else:
                fit_q, fit_c = extras(best)
                row.extend([len(best), len(fit_q ^ true_q), len(fit_c ^ true_c),
                            ' '.join(f'{EDGES[i][0]}>{EDGES[i][1]}' for i in best)])
            rows.append(row)
    return rows


HEAD = 'k fifths rep seed loci method retained false budget quartet_error cluster_error edges'.split()


SAVED = Path(__file__).with_name('fits.csv')


def summarize(rows):
    groups = {}
    truth_record = {}
    expect = [(case, n, m) for case in TRIALS for n in TIMES for m in METHODS]
    for ((k,g,j), n, method), row in zip(expect, rows, strict=True):
        assert tuple(map(int, row[:5])) == (k,g,j,14750000+TRIALS.index((k,g,j)),n)
        assert row[5] == method
        value = groups.setdefault((k,g,n,method), [0]*5)
        if row[8] == 'infeasible':
            raise ValueError('The retained evidence has no cover')
        budget, qerr, cerr = map(int, row[8:11])
        if method == 'sequential':
            key = k,g,j
            assert budget >= truth_record.get(key, 0)
            truth_record[key] = budget
        for i, x in enumerate((budget == k, budget > k, qerr == 0, cerr == 0, cerr)):
            value[i] += x
    for key, value in groups.items():
        print(*key, *value)
    return groups


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=4)
    args = parser.parse_args()
    validate()
    with SAVED.open() as fp:
        reader = csv.reader(fp)
        assert next(reader) == HEAD
        saved = list(reader)
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        rows = [[str(v) for v in row] for batch in pool.map(trial, TRIALS) for row in batch]
    assert rows == saved
    summarize(rows)


if __name__ == '__main__':
    if not __debug__:
        sys.exit('Run with assertions enabled')
    main()
