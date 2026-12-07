"""Exact block decoding and finite posterior oracles."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random


def scc(graph):
    seen, order = set(), []
    reverse = {v: [] for v in graph}
    for v, children in graph.items():
        for child in children:
            reverse[child].append(v)
    for start in graph:
        if start in seen:
            continue
        seen.add(start)
        stack = [(start, iter(graph[start]))]
        while stack:
            v, children = stack[-1]
            child = next(children, None)
            if child is None:
                stack.pop()
                order.append(v)
            elif child not in seen:
                seen.add(child)
                stack.append((child, iter(graph[child])))
    seen.clear()
    parts = []
    for start in reversed(order):
        if start in seen:
            continue
        group, stack = [], [start]
        seen.add(start)
        while stack:
            v = stack.pop()
            group.append(v)
            for child in reverse[v]:
                if child not in seen:
                    seen.add(child)
                    stack.append(child)
        parts.append(tuple(group))
    return parts


def ordered_blocks(rows, weights):
    positive = {u: set() for row in rows for u in row}
    for (u, v), w in weights.items():
        if w > 0:
            positive[u].add(v)
            positive[v].add(u)
    components = scc(positive)
    owner = {u: tag for tag, part in enumerate(components) for u in part}
    precedes = {tag: set() for tag in range(len(components))}
    for row in rows:
        for u, v in zip(row, row[1:]):
            if owner[u] != owner[v]:
                precedes[owner[u]].add(owner[v])
    return [set(u for component in block for u in components[component])
            for block in scc(precedes)]


def column_pairs(alignment):
    return {pair for col in alignment for pair in combinations(sorted(col), 2)}


def score(weights, alignment):
    return sum(weights.get(pair, 0) for pair in column_pairs(alignment))


def prefix_dp(rows, weights):
    rows = [r for r in rows if r]
    lengths = tuple(map(len, rows))
    empty = (0,) * len(rows)
    table = {empty: (Q(0), None, None)}
    for prefix in product(*(range(n + 1) for n in lengths)):
        before = table[prefix][0]
        available = [i for i, n in enumerate(lengths) if prefix[i] < n]
        columns = {0: ((), Q(0))}
        for mask in range(1, 1 << len(available)):
            high = mask.bit_length() - 1
            base_mask = mask ^ (1 << high)
            i = available[high]
            site = rows[i][prefix[i]]
            partial, gain = columns[base_mask]
            col = partial + (site,)
            increment = gain + sum(weights.get((a, site), 0) for a in partial)
            columns[mask] = col, increment
            selected = {u[0] for u in col}
            next_prefix = tuple(n + (j in selected)
                                for j, n in zip((row[0][0] for row in rows), prefix))
            candidate = before + increment
            if next_prefix not in table or candidate > table[next_prefix][0]:
                table[next_prefix] = (candidate, prefix, col)
    result, cursor = [], lengths
    while cursor != empty:
        _, cursor, col = table[cursor]
        result.append(col)
    return table[lengths][0], tuple(reversed(result))


def decode(rows, weights):
    blocks = ordered_blocks(rows, weights)
    membership = {u: tag for tag, block in enumerate(blocks) for u in block}
    subrows = [defaultdict(list) for _ in blocks]
    for row in rows:
        for u in row:
            subrows[membership[u]][u[0]].append(u)
    alignment = []
    for entries in subrows:
        _, subsolution = prefix_dp([entries[i] for i in sorted(entries)], weights)
        alignment.extend(subsolution)
    return tuple(alignment)


def enumerate_alignments(rows):
    if not any(rows):
        yield ()
        return
    available = [i for i, row in enumerate(rows) if row]
    for k in range(1, len(available) + 1):
        for selected in combinations(available, k):
            column = tuple(rows[i][0] for i in selected)
            later = tuple(row[1:] if i in selected else row for i, row in enumerate(rows))
            for tail in enumerate_alignments(later):
                yield (column,) + tail


def all_pairs(rows):
    return [pair for i, left in enumerate(rows) for right in rows[i + 1:]
            for pair in product(left, right)]


def posterior(rows, samples, gap_factor):
    true_sets = [column_pairs(a) for a in samples]
    possible = all_pairs(rows)
    match = {pair: Q(sum(pair in truth for truth in true_sets), len(samples)) for pair in possible}
    gaps = {(u, j): Q(1) for i, row in enumerate(rows) for u in row
            for j in range(len(rows)) if i != j}
    for (u, v), p in match.items():
        gaps[u, v[0]] -= p
        gaps[v, u[0]] -= p
    w = {(u, v): p - gap_factor * (gaps[u, v[0]] + gaps[v, u[0]])
         for (u, v), p in match.items()}
    return match, gaps, gap_factor * sum(gaps.values()), w


def literal_score(rows, match, gaps, alignment, gap_factor):
    pairs = column_pairs(alignment)
    paired_occurrences = {(u, v[0]) for u, v in pairs} | {(v, u[0]) for u, v in pairs}
    return sum(match[pair] for pair in pairs) + gap_factor * sum(
        q for occurrence, q in gaps.items() if occurrence not in paired_occurrences
    )


def assert_row_order(rows, alignment):
    for i, row in enumerate(rows):
        assert tuple(u for col in alignment for u in col if u[0] == i) == row


def certificate(rows, weights, removed):
    retained = {pair: w for pair, w in weights.items() if pair not in removed}
    alignment = decode(rows, retained)
    upper = sum(prefix_dp([a, b], removed)[0] for a, b in combinations(rows, 2))
    return alignment, upper - score(removed, alignment)


def main():
    rng = Random(17)
    rows = tuple(tuple((i, j) for j in range(n)) for i, n in enumerate((2, 2, 1, 0)))
    layouts = tuple(enumerate_alignments(rows))
    assert ordered_blocks(rows[:2], {((0, 0), (1, 1)): 1, ((0, 1), (1, 0)): 1}) == [
        set(rows[0] + rows[1])
    ]
    expected = {((0, 0), (1, 0)): 1, ((0, 1), (1, 1)): 1}
    assert ordered_blocks(rows[:2], expected) == [{(0, 0), (1, 0)}, {(0, 1), (1, 1)}]
    for _ in range(35):
        refs = rng.choices(layouts, k=8)
        for factor in (Q(0), Q(1, 3), Q(1, 2), Q(2)):
            p, gaps, base, weights = posterior(rows, refs, factor)
            optimum = max(score(weights, a) for a in layouts)
            best = decode(rows, weights)
            assert_row_order(rows, best)
            assert score(weights, best) == optimum
            assert all(base + score(weights, a) == literal_score(rows, p, gaps, a, factor)
                       for a in layouts)
            omitted = {pair: w for pair, w in weights.items() if 0 < w < Q(2, 5)}
            candidate, bound = certificate(rows, weights, omitted)
            assert_row_order(rows, candidate)
            assert 0 <= optimum - score(weights, candidate) <= bound

    singleton = tuple(((i, 0),) for i in range(4))
    candidates = tuple(enumerate_alignments(singleton))
    refs = tuple(a for a in candidates if len(a) <= 2)
    p, gaps, base, w = posterior(singleton, refs, Q(1, 2))
    for a in candidates:
        pairs = column_pairs(a)
        mismatch = sum(len(pairs.symmetric_difference(column_pairs(ref))) for ref in refs)
        assert base + score(w, a) == 6 - Q(mismatch, len(refs))
    print(f"Exact blocks, omission bounds and gap gains on {len(layouts)} layouts across 140 posterior scores.")
    print(f"Coherent single-residue hardness identity on {len(candidates)} candidate displays.")


if __name__ == "__main__":
    main()
