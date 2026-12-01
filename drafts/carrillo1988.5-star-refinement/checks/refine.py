"""Exact fixed-spoke refinement for abstract strings. None denotes a gap."""
from collections import Counter
from itertools import combinations, product


def unit(x, y):
    return int(x != y)


def column_cost(column, price=unit):
    return sum(price(x, y) for x, y in combinations(column, 2))


def score(columns, price=unit):
    return sum(column_cost(column, price) for column in columns)


def refine_slot(words, price=unit):
    counts = Counter(words)
    counts.pop("", None)
    kinds = tuple(counts)
    kind_index = {word: i for i, word in enumerate(kinds)}
    size = len(kinds)
    weights = tuple(counts[w] for w in kinds)
    choices = {}

    values = {}
    for state in product(*(range(len(w) + 1) for w in kinds)):
        if not any(state):
            values[state] = 0
            continue
        best = None
        for mask in range(1, 1 << size):
            used = tuple(bool(mask & (1 << i)) for i in range(size))
            if any(take and p == 0 for take, p in zip(used, state)):
                continue
            parent = tuple(p - take for p, take in zip(state, used))
            col = tuple(w[p - 1] if take else None
                        for w, p, take in zip(kinds, state, used))
            delta = sum(weights[i] * weights[j] * price(col[i], col[j])
                        for i, j in combinations(range(size), 2))
            candidate = values[parent] + delta
            if best is None or candidate < best:
                best = candidate
                choices[state] = parent, col
        values[state] = best

    state = tuple(map(len, kinds))
    columns = []
    while any(state):
        state, col = choices[state]
        columns.append(tuple(col[kind_index[w]] if w else None for w in words))
    return columns[::-1]


def refine(center, spokes, price=unit):
    """Spokes list the (center symbol, row symbol) columns in row order."""
    anchors = [[letter] for letter in center]
    words = [[""] for _ in range(len(center) + 1)]
    for spoke in spokes:
        insertions = [[] for _ in words]
        p = 0
        for a, b in spoke:
            if a is None:
                if b is None:
                    raise ValueError("double gap in spoke")
                insertions[p].append(b)
            else:
                if p == len(center) or center[p] != a:
                    raise ValueError("center disagrees with spoke")
                anchors[p].append(b)
                p += 1
        if p != len(center):
            raise ValueError("truncated spoke")
        for j, letters in enumerate(insertions):
            words[j].append("".join(letters))
    result = []
    for j, block in enumerate(words):
        result.extend(refine_slot(block, price))
        if j < len(center):
            result.append(tuple(anchors[j]))
    return result
