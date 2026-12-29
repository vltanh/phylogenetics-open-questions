"""Reference algorithms on synthetic position scores and ordered contact maps.

Positions use zero-based indices. A gap run costs opening for its first step
and extension for each additional step in the same direction. The optimizer
keeps all predecessor tables for traceback.
"""

from collections import defaultdict
from math import log

MATCH = (1, 1)
GAPS = ((1, 0), (0, 1))
MOVES = (MATCH, *GAPS)


def profile_scores(left, right, left_background, right_background, original,
                   tolerance=1e-12, iterations=10000):
    """Numerically form the unconstrained KL projection and expected log odds."""
    size = len(original)
    target = [list(row) for row in original]
    for _ in range(iterations):
        for i in range(size):
            scale = left_background[i] / sum(target[i])
            target[i] = [weight * scale for weight in target[i]]
        for j in range(size):
            scale = right_background[j] / sum(target[i][j] for i in range(size))
            for i in range(size):
                target[i][j] *= scale
        residual = max(abs(sum(target[i]) - left_background[i]) for i in range(size))
        if residual <= tolerance:
            break
    else:
        raise ArithmeticError("composition adjustment did not reach the requested tolerance")
    odds = [[log(target[i][j] / (left_background[i] * right_background[j]))
             for j in range(size)] for i in range(size)]
    return [[sum(a[i] * b[j] * odds[i][j] for i in range(size) for j in range(size))
             for b in right] for a in left]


def frontiers(length, contacts):
    last = [-1] * length
    for (left, right), weight in contacts.items():
        if weight:
            last[left] = max(last[left], right)
    active = set()
    result = [frozenset()]
    for column in range(length):
        active = {past for past in active if last[past] > column}
        if last[column] > column:
            active.add(column)
        result.append(frozenset(active))
    return result


def alignment_score(path, matches, contacts_a, contacts_b, opening, extension, scale):
    """Full score, recomputed without discarding old matches."""
    i = j = 0
    last = MATCH
    score = 0
    paired = []
    for move in path:
        if move == MATCH:
            score += matches[i][j] + scale * sum(
                contacts_a.get((u, i), 0) * contacts_b.get((v, j), 0)
                for u, v in paired
            )
            paired.append((i, j))
        else:
            score -= extension if move == last else opening
        i += move[0]
        j += move[1]
        last = move
    assert i == len(matches) and j == len(matches[0])
    return score


def optimal_alignment(matches, contacts_a, contacts_b, opening, extension, scale=1):
    """Return optimal score and a path for the supplied match scores and contacts."""
    m, n = len(matches), len(matches[0])
    active_a = frontiers(m, contacts_a)
    active_b = frontiers(n, contacts_b)
    grid = [[{} for _ in range(n + 1)] for _ in range(m + 1)]
    grid[0][0][(MATCH, ())] = (0, None)

    for i in range(m + 1):
        for j in range(n + 1):
            for (last, memory), (score, _) in grid[i][j].items():
                for move in MOVES:
                    ni, nj = i + move[0], j + move[1]
                    if ni > m or nj > n:
                        continue
                    retained = tuple((u, v) for u, v in memory
                                     if u in active_a[ni] and v in active_b[nj])
                    if move == MATCH:
                        increment = matches[i][j] + scale * sum(
                            contacts_a.get((u, i), 0) * contacts_b.get((v, j), 0)
                            for u, v in memory
                        )
                        if i in active_a[ni] and j in active_b[nj]:
                            retained += ((i, j),)
                    else:
                        increment = -(extension if move == last else opening)
                    state = move, retained
                    candidate = score + increment
                    previous = grid[ni][nj].get(state)
                    if previous is None or candidate > previous[0]:
                        grid[ni][nj][state] = (candidate, (i, j, (last, memory)))

    state, (score, previous) = max(grid[m][n].items(), key=lambda item: item[1][0])
    path = []
    while previous is not None:
        path.append(state[0])
        pi, pj, state = previous
        previous = grid[pi][pj][state][1]
    return score, tuple(reversed(path))


def add_arc(graph, start, end, capacity, cost):
    """Install a residual arc and return the mutable forward record."""
    forward = [end, len(graph[end]), capacity, cost]
    backward = [start, len(graph[start]), 0, -cost]
    graph[start].append(forward)
    graph[end].append(backward)
    return forward


def augment_shortest_path(graph, origin, target):
    """Send one unit along a shortest path in the current residual graph."""
    distance = [None] * len(graph)
    previous = [None] * len(graph)
    distance[origin] = 0
    for _ in range(len(graph) - 1):
        changed = False
        for vertex, outgoing in enumerate(graph):
            if distance[vertex] is None:
                continue
            for index, (neighbor, _, capacity, cost) in enumerate(outgoing):
                candidate = distance[vertex] + cost
                if capacity and (distance[neighbor] is None or candidate < distance[neighbor]):
                    distance[neighbor] = candidate
                    previous[neighbor] = vertex, index
                    changed = True
        if not changed:
            break
    vertex = target
    while vertex != origin:
        earlier, index = previous[vertex]
        arc = graph[earlier][index]
        arc[2] -= 1
        graph[vertex][arc[1]][2] += 1
        vertex = earlier


def optimal_trim(length, contacts, width):
    """Return a maximum-weight subset of nonnegative contacts at the given width."""
    if width < 0 or any(weight < 0 for weight in contacts.values()):
        raise ValueError("expected a nonnegative width and nonnegative contact weights")
    if width == 0:
        return {}
    if max(map(len, frontiers(length, contacts))) <= width:
        return contacts.copy()

    by_start = defaultdict(list)
    for (u, v), weight in contacts.items():
        if weight:
            by_start[u].append((v, weight))

    graph = [[] for _ in range(length + 1 + len(by_start))]
    for cut in range(length):
        add_arc(graph, cut, cut + 1, width, 0)

    interval_arcs = []
    for offset, (start, suffix) in enumerate(sorted(by_start.items())):
        choice_vertex = length + 1 + offset
        add_arc(graph, start, choice_vertex, 1, 0)
        weight = 0
        for end, contact in sorted(suffix):
            weight += contact
            arc = add_arc(graph, choice_vertex, end, 1, -weight)
            interval_arcs.append((start, end, arc))

    for _ in range(width):
        augment_shortest_path(graph, 0, length)
    cutoffs = {start: end for start, end, arc in interval_arcs if arc[2] == 0}
    return {(u, v): weight for (u, v), weight in contacts.items()
            if u in cutoffs and v <= cutoffs[u]}


def pruning_bound(contacts_a, contacts_b, trimmed_a, trimmed_b, scale=1):
    drop_a = sum(weight for edge, weight in contacts_a.items() if edge not in trimmed_a)
    drop_b = sum(weight for edge, weight in contacts_b.items() if edge not in trimmed_b)
    return scale * (drop_a * max(contacts_b.values(), default=0)
                    + drop_b * max(contacts_a.values(), default=0))
