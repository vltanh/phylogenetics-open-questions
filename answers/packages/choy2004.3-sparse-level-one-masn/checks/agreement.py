"""Maximum topological agreement of binary level-one networks on a common label set.

Inputs are (children, labels, root) in child-first vertex order, with labels
indexed from zero. Each result is a score and an immutable tree of integers
and unordered binary branches. The separator solver uses dense array access
for ports, stamped work rows and bucketed local intersections.
"""

from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class State:
    label: int | None
    descents: tuple
    joins: tuple


@dataclass
class Code:
    states: list
    root: int
    ranks: list
    parents: list
    targets: list
    splits: list
    owners: list


def encode(network):
    """Index full and trimmed states by twice the vertex and the next index."""
    children, labels, root = network
    n = len(children)
    parents = [[] for _ in children]
    assert root == n-1
    for u, row in enumerate(children):
        assert len(row) <= 2 and len(row) == len(set(row))
        assert (u in labels) == (not row)
        for v in row:
            assert 0 <= v < u
            parents[v].append(u)

    targets = [None]*n
    splits = [None]*n
    owners = [None]*n
    pending = [None]*n
    lengths = [0]*n
    for u, row in enumerate(children):
        flags = [pending[v] for v in row if pending[v] is not None]
        if len(flags) == 2:
            a, b = flags
            assert a == b and owners[a] is None and lengths[a]
            splits[u] = a
            owners[a] = u
        elif flags:
            h, = flags
            targets[u] = pending[u] = h
            lengths[h] += 1
        if len(parents[u]) == 2:
            assert len(flags) != 1
            pending[u] = u
        else:
            assert len(parents[u]) == int(u != root)
            assert u == root or len(row) != 1
    assert pending[root] is None

    ranks = [0]*n
    for u in reversed(range(n)):
        if u == root:
            ranks[u] = 1
        elif len(parents[u]) == 1:
            ranks[u] = ranks[parents[u][0]]+1
        else:
            ranks[u] = ranks[owners[u]] + lengths[u] + 1

    states = []
    for u, row in enumerate(children):
        for trim in (False, True):
            if trim and targets[u] is None:
                states.append(State(None, (), ()))
                continue
            moves = []
            for v in row:
                if not trim or (v != targets[u] and targets[v] != targets[u]):
                    moves.append(2*v)
                if targets[v] is not None and (not trim or targets[u] != v):
                    moves.append(2*v+1)
            pairs = [(a, b) for a in moves for b in moves
                     if a//2 != b//2 and (splits[u] is None or a % 2 or b % 2)]
            states.append(State(labels.get(u), tuple(moves), tuple(pairs)))
    return Code(states, 2*root, ranks, parents, targets, splits, owners)


def stride(n):
    b = 1
    while b**3 <= n:
        b += 1
    return b


@dataclass
class Separator:
    code: Code
    b: int
    seeds: list
    marks: list
    ports: list
    front: list
    prev: list
    literal: list
    locals: list


def partition(network, b):
    children, labels, _ = network
    code = encode(network)
    residues = [[] for _ in range(b)]
    for v, row in enumerate(code.parents):
        for parent in row:
            for j in range(code.ranks[parent]+1, code.ranks[v]+1):
                bucket = residues[j % b]
                if not bucket or bucket[-1] != v:
                    bucket.append(v)
    seeds = min(residues, key=len)
    active = [False]*len(children)
    marked = [False]*len(children)
    for v in seeds:
        active[v] = marked[v] = True
    for v, row in enumerate(children):
        live = sum(active[u] for u in row)
        active[v] |= bool(live)
        h = code.splits[v]
        if live == 2 and (h is None or not active[h]):
            marked[v] = True
    for u, h in enumerate(code.targets):
        if marked[u] and h is not None and active[h]:
            marked[code.owners[h]] = True

    marks = [m for m in marked for _ in range(2)]
    ports = [i for i, m in enumerate(marks) if m]
    front = []
    prev = [[] for _ in marks]
    literal = [None]*len(labels)
    for u, node in enumerate(code.states):
        if node.label is not None:
            assert literal[node.label] is None
            literal[node.label] = u
        boundary = []
        if marks[u]:
            boundary.append(u)
        else:
            for v in node.descents:
                prev[v].append(u)
                for z in front[v]:
                    if z not in boundary:
                        boundary.append(z)
            assert len(boundary) <= 2
            assert not any(front[a] and front[c] for a, c in node.joins)
        front.append(tuple(boundary))
    return Separator(code, b, seeds, marks, ports, front, prev, literal, [])


def local_ancestors(side, opposite):
    seen = [-1]*len(side.marks)
    for i, v in enumerate(side.literal):
        row = []
        if not side.marks[v] and not opposite.marks[opposite.literal[i]]:
            stack = [v]
            while stack:
                u = stack.pop()
                if seen[u] != i:
                    row.append(u)
                    seen[u] = i
                    stack.extend(side.prev[u])
        side.locals.append(row)
        assert len(row) <= 4*side.b


EMPTY = (0, None)


def joined(a, b):
    if not a[0]:
        return b
    if not b[0]:
        return a
    return (a[0]+b[0], (a[1], b[1]))


def best(a, b):
    return b if b[0] > a[0] else a


def cell(left, right, u, z, read):
    a, b = left[u], right[z]
    value = (1, a.label) if a.label is not None and a.label == b.label else EMPTY
    for x in a.descents:
        value = best(value, read(x, z))
    for y in b.descents:
        value = best(value, read(u, y))
    for (s, t), (q, r) in product(a.joins, b.joins):
        value = best(value, joined(read(s, q), read(t, r)))
        value = best(value, joined(read(s, r), read(t, q)))
    return value


def full_agreement(left, right):
    rows = []
    for u in range(len(left)):
        rows.append([])
        for z in range(len(right)):
            rows[u].append(cell(left, right, u, z, lambda i, j: rows[i][j]))
    return rows


def schedule(a, b):
    """Bucket local Cartesian products and merge ports in child-first order."""
    rows = [[] for _ in a.marks]
    columns = [[] for _ in b.marks]
    size = 0
    for left, right in zip(a.locals, b.locals, strict=True):
        size += len(left)*len(right)
        for z in right:
            columns[z].extend(left)
    seen = [-1]*len(rows)
    for z, column in enumerate(columns):
        if b.marks[z]:
            for row in rows:
                row.append(z)
        else:
            for u in a.ports:
                rows[u].append(z)
            for u in column:
                if seen[u] != z:
                    rows[u].append(z)
                    seen[u] = z
    return rows, size


class Border:
    """Store S and W with the opposite marked state fixed."""

    def __init__(self, local, opposite):
        self.local = local
        self.entries = [None]*len(opposite.marks)
        self.weights = [None]*len(opposite.marks)
        for r in opposite.ports:
            self.entries[r] = [None]*len(local.marks)
            self.weights[r] = [None]*len(local.marks)

    def put(self, u, r, value):
        i = self.local
        self.entries[r][u] = value
        weights = []
        for x in i.front[u]:
            option = EMPTY
            if not i.marks[u]:
                for a in i.code.states[u].descents:
                    if x in i.front[a]:
                        option = best(option, self.side(a, x, r))
                for a, b in i.code.states[u].joins:
                    if x in i.front[b]:
                        option = best(option, self.entries[r][a])
            weights.append(option)
        self.weights[r][u] = tuple(weights)

    def side(self, u, x, r):
        return self.weights[r][u][self.local.front[u].index(x)]


class Compressed:
    """Exact sparse table with an implicit value for every omitted cell."""

    def __init__(self, left, right, width=None):
        n = len(left[1])
        b = stride(n) if width is None else width
        a = self.left = partition(left, b)
        c = self.right = partition(right, b)
        local_ancestors(a, c)
        local_ancestors(c, a)
        self.ac = Border(a, c)
        self.ca = Border(c, a)
        self.crossed = 0
        plan, proposed = schedule(a, c)
        self.rows = []
        self.retained = sum(map(len, plan))
        self.work = (len(left[0])+len(right[0]) + proposed + self.retained
                     + sum(map(len, a.front))*len(c.ports)
                     + sum(map(len, c.front))*len(a.ports))
        if width is None:
            assert self.work**3 <= 6464**3 * n**5

        width = max(len(s.descents) for s in a.code.states) + 1
        cache = [[None]*len(c.marks) for _ in range(width)]
        seen = [[-1]*len(c.marks) for _ in range(width)]
        slots = [-1]*len(a.marks)
        for u, order in enumerate(plan):
            slots[u] = 0
            for idx, child in enumerate(a.code.states[u].descents, 1):
                slots[child] = idx
                for z, value in self.rows[child]:
                    seen[idx][z] = u
                    cache[idx][z] = value

            def read(i, j):
                pos = slots[i]
                if seen[pos][j] == u:
                    return cache[pos][j]
                assert not a.marks[i] and not c.marks[j]
                return self.shortcut(i, j)

            row = []
            for z in order:
                value = cell(a.code.states, c.code.states, u, z, read)
                row.append((z, value))
                seen[0][z] = u
                cache[0][z] = value
                if c.marks[z]:
                    self.ac.put(u, z, value)
                if a.marks[u]:
                    self.ca.put(z, u, value)
            self.rows.append(row)
            if u == a.code.root:
                self.result = read(u, c.code.root)

    def shortcut(self, u, z):
        left = self.left.front[u]
        right = self.right.front[z]
        v = EMPTY
        for x in left:
            v = best(v, self.ca.entries[x][z])
        for r in right:
            v = best(v, self.ac.entries[r][u])
        w = v
        for x, r in product(left, right):
            w = best(w, joined(self.ac.side(u, x, r), self.ca.side(z, r, x)))
        if w[0] > v[0]:
            self.crossed += 1
        return w

    def expand(self):
        """Materialize the rectangular table for testing only."""
        for u, row in enumerate(self.rows):
            stored = dict(row)
            for z in range(len(self.right.marks)):
                yield u, z, stored[z] if z in stored else self.shortcut(u, z)
