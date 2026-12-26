"""Exact fixed-library fragment selection along a constraint decomposition."""

from collections import defaultdict
from dataclasses import dataclass
from heapq import heappop, heappush
from itertools import combinations


@dataclass(frozen=True)
class Fragment:
    left: int
    right: int
    start_left: int
    start_right: int
    length: int
    weight: int

    def pairs(self):
        return (((0, self.left, self.start_left + offset),
                 (0, self.right, self.start_right + offset))
                for offset in range(self.length))


def fragment_flag(index):
    return (1, index, 0)


def overlap_pairs(fragments):
    """Report each pair of fragments with overlapping spans on the same row pair."""
    by_pair = defaultdict(list)
    for i, f in enumerate(fragments):
        by_pair[f.left, f.right].append(i)
    overlaps = set()
    for indices in by_pair.values():
        for start in ("start_left", "start_right"):
            active = set()
            ends = []
            for i in sorted(indices, key=lambda j: getattr(fragments[j], start)):
                current = getattr(fragments[i], start)
                while ends and ends[0][0] <= current:
                    _, j = heappop(ends)
                    active.remove(j)
                for j in active:
                    overlaps.add(tuple(sorted((i, j))))
                active.add(i)
                heappush(ends, (current + fragments[i].length, i))
    return overlaps


class ConstraintGraph:
    def __init__(self, fragments):
        self.fragments = tuple(fragments)
        positions = defaultdict(set)
        self.constraints = []
        for i, f in enumerate(self.fragments):
            if f.left >= f.right or f.length < 1 or min(f.start_left, f.start_right) < 0:
                raise ValueError("Use ordered endpoints in different rows and nonempty valid spans")
            for u, v in f.pairs():
                positions[u[1]].add(u)
                positions[v[1]].add(v)
                self.constraints.append(("equality", (fragment_flag(i), u, v)))
        self.rows = {row: sorted(occupied) for row, occupied in positions.items()}
        for occupied in self.rows.values():
            self.constraints.extend(("order", (u, v)) for u, v in zip(occupied, occupied[1:]))
        self.constraints.extend(("overlap", (fragment_flag(i), fragment_flag(j)))
                                for i, j in overlap_pairs(self.fragments))

    def band_path(self, shifts=None):
        """Build a path decomposition, visiting only interval start/end events."""
        if shifts is None:
            shifts = {}
        difference = max((abs(f.start_left + shifts.get(f.left, 0)
                              - f.start_right - shifts.get(f.right, 0))
                          for f in self.fragments), default=0)
        intervals = {}
        for row, residues in self.rows.items():
            offset = shifts.get(row, 0)
            times = [v[2] + offset for v in residues]
            for i, (v, time) in enumerate(zip(residues, times, strict=True)):
                next_time = times[i + 1] if i + 1 < len(times) else time
                intervals[v] = (time, max(time + difference, next_time))
        events = defaultdict(lambda: ([], []))
        for i, f in enumerate(self.fragments):
            left = f.start_left + shifts.get(f.left, 0)
            right = f.start_right + shifts.get(f.right, 0)
            intervals[fragment_flag(i)] = min(left, right), max(left, right) + f.length - 1
        for vertex, (start, end) in intervals.items():
            events[start][0].append(vertex)
            events[end][1].append(vertex)
        bags = []
        active = set()
        for time in sorted(events):
            starts, ends = events[time]
            active.update(starts)
            if not bags or active != bags[-1]:
                bags.append(frozenset(active))
            active.difference_update(ends)
        return tuple(bags or [frozenset()]), difference, intervals


def bag_orders(bag):
    """Enumerate ordered partitions with strictly increasing positions in each row."""
    rows = defaultdict(list)
    for vertex in sorted(bag):
        if vertex[0] == 0:
            rows[vertex[1]].append(vertex)
    profiles = tuple(tuple(row) for row in rows.values())
    cursors = [0] * len(profiles)
    columns = []

    def enumerate_orders():
        choices = [i for i, row in enumerate(profiles) if cursors[i] < len(row)]
        if not choices:
            yield tuple(columns)
            return
        for length in range(1, len(choices) + 1):
            for group in combinations(choices, length):
                columns.append(tuple(profiles[i][cursors[i]] for i in group))
                for i in group:
                    cursors[i] += 1
                yield from enumerate_orders()
                for i in group:
                    cursors[i] -= 1
                columns.pop()

    yield from enumerate_orders()


def project(state, separator):
    columns, flags = state
    restricted = (tuple(v for v in block if v in separator) for block in columns)
    return tuple(block for block in restricted if block), flags & separator


def solve(graph, bags, parents):
    """Return optimal weight and chosen indices for a rooted tree decomposition."""
    if len(parents) != len(bags) or not bags or parents[0] != -1:
        raise ValueError("Supply a nonempty rooted tree decomposition")
    top = {}
    children = [[] for _ in bags]
    depth = [0] * len(bags)
    separators = [frozenset() for _ in bags]
    for i, bag in enumerate(bags):
        if i:
            parent = parents[i]
            if not 0 <= parent < i:
                raise ValueError("Parents must precede their children")
            depth[i] = depth[parent] + 1
            children[parent].append(i)
            separators[i] = bag & bags[parent]
        for vertex in bag:
            top.setdefault(vertex, i)
    local = [defaultdict(list) for _ in bags]
    for kind, scope in graph.constraints:
        home = max((top[v] for v in scope), key=lambda i: depth[i])
        if any(v not in bags[home] for v in scope):
            raise ValueError("No bag covers a constraint scope")
        local[home][kind].append(scope)

    tables = [{} for _ in bags]
    for i in reversed(range(len(bags))):
        flags = sorted(v for v in bags[i] if v[0] == 1)
        weight = {v: graph.fragments[v[1]].weight for v in flags if top[v] == i}
        for columns in bag_orders(bags[i]):
            ranks = {v: rank for rank, block in enumerate(columns) for v in block}
            blocked = {f for f, u, v in local[i]["equality"] if ranks[u] != ranks[v]}
            available = [v for v in flags if v not in blocked]
            for length in range(len(available) + 1):
                for selected in combinations(available, length):
                    state = columns, frozenset(selected)
                    if any(f in state[1] and g in state[1] for f, g in local[i]["overlap"]):
                        continue
                    value = sum(weight.get(v, 0) for v in selected)
                    for child in children[i]:
                        child_entry = tables[child].get(project(state, separators[child]))
                        if child_entry is None:
                            break
                        value += child_entry[0]
                    else:
                        key = project(state, separators[i])
                        if key not in tables[i] or value > tables[i][key][0]:
                            tables[i][key] = value, state

    root_key = (), frozenset()
    value = tables[0][root_key][0]
    selected = []
    todo = [(0, root_key)]
    while todo:
        i, key = todo.pop()
        _, state = tables[i][key]
        selected.extend(v[1] for v in state[1] if top[v] == i)
        todo.extend((child, project(state, separators[child])) for child in children[i])
    return value, tuple(sorted(selected))


def solve_banded(fragments, shifts=None):
    graph = ConstraintGraph(tuple(fragments))
    bags, _, _ = graph.band_path(shifts)
    return solve(graph, bags, tuple(range(-1, len(bags) - 1)))
