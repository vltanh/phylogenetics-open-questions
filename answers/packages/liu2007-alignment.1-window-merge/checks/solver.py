"""Optimize the Divide-ant-msa column score with selected profile windows open."""
from collections import Counter
from itertools import chain, combinations, product
from math import comb

GAP = None


def pair_score(a, b):
    if a == b:
        return 0 if a is GAP else 2
    return -2 if a is GAP or b is GAP else -1


def score(alignment):
    return sum(pair_score(a, b) for col in zip(*alignment) for a, b in combinations(col, 2))


def profile_blocks(rows, windows):
    """Produce immutable columns and row subwords for half-open open windows."""
    if not rows or len(set(map(len, rows))) != 1:
        raise ValueError("Supply a nonempty group of equal-width rows")
    cols = tuple(zip(*rows))
    if any(all(x is GAP for x in c) for c in cols):
        raise ValueError("Remove group-wide all-gap columns before indexing windows")
    a = 0
    for start, end in windows:
        if not a <= start < end <= len(cols):
            raise ValueError("Supply sorted, disjoint, nonempty half-open windows")
        for c in cols[a:start]:
            yield "locked", c
        yield "open", tuple(tuple(x for x in row[start:end] if x is not GAP) for row in rows)
        a = end
    for c in cols[a:]:
        yield "locked", c


def edge(target, runs):
    counts = Counter()
    for letter, rows in runs:
        counts[letter] += len(rows)
    return target, runs, counts


def group_graph(rows, windows, compress=True):
    """Acyclic column emitter with concatenation of blocks as graph composition."""
    graph = [[]]
    for tag, block in profile_blocks(rows, windows):
        source = len(graph) - 1
        if tag == "locked":
            runs = tuple((letter, (i,)) for i, letter in enumerate(block) if letter is not GAP)
            graph[source].append(edge(source + 1, runs))
            graph.append([])
            continue
        classes = {}
        words, members = [], []
        for i, word in enumerate(block):
            if not word:
                continue
            if compress and word in classes:
                members[classes[word]].append(i)
            else:
                classes[word] = len(words)
                words.append(word)
                members.append([i])
        steps = tuple(tuple(m) for m in members)
        lengths = tuple(map(len, words))
        prefixes = list(product(*(range(L + 1) for L in lengths)))
        states = {x: source + i for i, x in enumerate(prefixes)}
        graph.extend([] for _ in prefixes[1:])
        for x in prefixes[:-1]:
            ready = tuple(i for i, j in enumerate(x) if j < lengths[i])
            for selected_size in range(1, len(ready) + 1):
                for chosen in combinations(ready, selected_size):
                    y = tuple(j + (i in chosen) for i, j in enumerate(x))
                    runs = tuple((words[i][x[i]], steps[i]) for i in chosen)
                    graph[states[x]].append(edge(states[y], runs))
    return graph


def column_score(total_rows, a, b):
    occupancy = sum(a.values()) + sum(b.values())
    matches = sum(comb(a.get(x, 0) + b.get(x, 0), 2) for x in a.keys() | b.keys())
    return 3 * matches - comb(occupancy, 2) - 2 * occupancy * (total_rows - occupancy)


def product_scores(X, Y, n, initial, remember=False):
    best, back = dict(initial), {}
    for i, outgoing_x in enumerate(X):
        for j, outgoing_y in enumerate(Y):
            if (i, j) not in best:
                continue
            value = best[i, j]
            for a, ex, cx in chain(((i, (), {}),), outgoing_x):
                for b, ey, cy in chain(((j, (), {}),), outgoing_y):
                    if (a, b) == (i, j):
                        continue
                    candidate = value + column_score(n, cx, cy)
                    if (a, b) not in best or candidate > best[a, b]:
                        best[a, b] = candidate
                        if remember:
                            back[a, b] = (i, j), ex, ey
    return best, back


def reverse_graph(graph):
    terminal = len(graph) - 1
    reverse = [[] for _ in graph]
    for i, outgoing in enumerate(graph):
        for j, runs, counts in outgoing:
            reverse[terminal - j].append((terminal - i, runs, counts))
    return reverse


def rank_single_windows(left, right, candidates):
    """Score opening each candidate interval in the left profile, one at a time."""
    X, Y = group_graph(left, ()), group_graph(right, ())
    n = len(left) + len(right)
    u, v = len(X) - 1, len(Y) - 1
    start = {(0, 0): 0}
    forward, _ = product_scores(X, Y, n, start)
    reverse, _ = product_scores(reverse_graph(X), reverse_graph(Y), n, start)
    values = {}
    for a, b in candidates:
        if not 0 <= a < b <= u:
            raise ValueError("A candidate must be a nonempty half-open interval in the left profile")
        fragment = tuple(row[a:b] for row in left)
        window = group_graph(fragment, ((0, b - a),))
        seed = {(0, j): forward[a, j] for j in range(v + 1)}
        local, _ = product_scores(window, Y, n, seed)
        values[a, b] = max(local[len(window) - 1, j] + reverse[u - b, v - j]
                           for j in range(v + 1))
    return forward[u, v], values


def merge(left, right, open_left=(), open_right=(), *, compress=True):
    """Return an optimal complete alignment, its score, and the group state counts."""
    X = group_graph(left, open_left, compress)
    Y = group_graph(right, open_right, compress)
    n = len(left) + len(right)
    best, back = product_scores(X, Y, n, {(0, 0): 0}, remember=True)
    end = state = len(X) - 1, len(Y) - 1
    cols = []
    while state != (0, 0):
        state, ex, ey = back[state]
        col = [GAP] * n
        for letter, indices in ex:
            for i in indices:
                col[i] = letter
        for letter, indices in ey:
            for j in indices:
                col[len(left) + j] = letter
        cols.append(tuple(col))
    alignment = tuple(tuple(c[i] for c in reversed(cols)) for i in range(n))
    return alignment, best[end], (len(X), len(Y))
