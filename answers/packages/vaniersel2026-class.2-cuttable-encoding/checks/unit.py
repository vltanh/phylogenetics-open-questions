"""Exercise the Latin array construction and a finite unit-length collision."""

from collections import deque
from itertools import product
from random import Random


def side(word, tables, size):
    """Read the left boundary of the successive rows over Z/size."""
    current = list(word)
    array = [tuple(current)]
    for perms in tables:
        current = [(p[current[i]] + current[i + 1]) % size for i, p in enumerate(perms)]
        array.append(tuple(current))
    return tuple(row[0] for row in array), array


def solve_side(boundary, tables, size):
    """Recover the top word by filling one column at a time."""
    out, current = [], list(boundary)
    for i in range(len(boundary)):
        out.append(current[0])
        current = [(current[j + 1] - tables[j][i][current[j]]) % size
                   for j in range(len(current) - 1)]
    return tuple(out)


def check_splice(x, y, tables, size):
    _, a = side(x, tables, size)
    boundary, b = side(y, tables, size)
    hits = 0
    for u, row in enumerate(a):
        for t, value in enumerate(row):
            if value != b[u][t]:
                continue
            hits += 1
            # At row u, retain the desired left entries and the original right entries.
            z = b[u][:t] + row[t:]
            for r in reversed(range(u)):
                prev = list(a[r])
                for i in reversed(range(t)):
                    prev[i] = tables[r][i].index((z[i] - prev[i + 1]) % size)
                z = tuple(prev)
            first, _ = side(z, tables, size)
            w = solve_side(first[:u] + boundary[u:], tables, size)
            assert z[t:] == x[t:]
            assert side(w, tables, size)[0][u:] == boundary[u:]
            assert z[:t + u + 1] == w[:t + u + 1]
    return hits


def table_tests():
    rng = Random(1869)
    for d, size in [(2, 2), (5, 4), (8, 8), (10, 32)]:
        tables = [[rng.sample(range(size), size) for _ in range(d - r - 1)]
                  for r in range(d - 1)]
        sample = list(product(range(size), repeat=d)) if d == 2 else [
            tuple(rng.randrange(size) for _ in range(d)) for _ in range(32)]
        hits = 0
        for x in sample:
            assert solve_side(side(x, tables, size)[0], tables, size) == x
            for y in sample:
                n = check_splice(x, y, tables, size)
                if size == 2:
                    assert n
                hits += n
        assert hits > 0
    for q in [1, 2, 5, 17]:
        k = q + 5
        budget = (2**k)**4
        m = (4*k + 1)*budget
        assert (2 * k * (2*m) + 1) * budget <= m*m
        d = 2*m
        height = k*d + 3
        for t, u in [(0, 0), (0, d-1), (d-1, 0), (m, m-1)]:
            source = 2*(k*t+3)
            target = 2*(k*u+3)
            relay = 2*(k*(d-t-u-1)+1)
            detour = source + target + relay + 2*(q+1)
            assert detour == 2*(d*k-k+q+8)
            assert detour < 2*(height+1)


def gf4(word):
    """Rows over F4. Nonzero field elements are powers of a fixed generator."""
    row, boundary = list(word), []
    hit = False
    for u in range(len(word)):
        boundary.append(row[0])
        hit |= 0 in row
        for i in range(len(word) - 1 - u):
            exp = (i + 1) if u == 2 else 0
            a = row[i]
            scaled = ((a - 1 + exp) % 3 + 1) if a else 0
            row[i] = scaled ^ row[i + 1]
        row.pop()
    return tuple(boundary), hit


def packed(word):
    return sum(v << (2*i) for i, v in enumerate(word))


def check_field():
    values = {}
    for word in product(range(4), repeat=5):
        y, hit = gf4(word)
        assert hit
        values[packed(word)] = packed(y)
    assert len(set(values.values())) == len(values)
    # Additivity gives the all-pairs conclusion from the test on differences.
    for bit in range(10):
        for x in values:
            assert values[x ^ (1 << bit)] == values[x] ^ values[1 << bit]


class Network:
    def __init__(self):
        self.edges = []
        self.chains = set()
        self.leaves = []
        self.ports = []

    def vertex(self):
        self.edges.append([])
        return len(self.edges) - 1

    def join(self, u, v):
        assert u != v and v not in self.edges[u]
        self.edges[u].append(v)
        self.edges[v].append(u)

    def full_tree(self, height):
        root = self.vertex()
        current = [root]
        for _ in range(height):
            children = []
            for u in current:
                for _ in range(2):
                    v = self.vertex()
                    self.join(u, v)
                    children.append(v)
            current = children
        return root, current

    def chain(self, u, v):
        self.join(u, v)
        self.chains.add((u, v))
        self.chains.add((v, u))
        for w in (u, v):
            leaf = self.vertex()
            self.leaves.append(leaf)
            self.ports.append(w)
            self.join(leaf, w)

    def validate(self):
        leaves = set(self.leaves)
        assert all(len(edges) == (1 if u in leaves else 3)
                   for u, edges in enumerate(self.edges))
        assert len(self.ports) == len(set(self.ports))
        assert all(self.edges[x] == [v] for x, v in zip(self.leaves, self.ports))
        d = bfs(self.edges, 0)
        assert -1 not in d
        # Every cycle needs a chain edge, whose endpoints have pendant bridges.
        forest = [[v for v in es if (u, v) not in self.chains]
                  for u, es in enumerate(self.edges)]
        seen = set()
        for u in range(len(forest)):
            if u not in seen:
                queue = [(u, None)]
                seen.add(u)
                for v, parent in queue:
                    for w in forest[v]:
                        if w != parent:
                            assert w not in seen
                            seen.add(w)
                            queue.append((w, v))
        return forest


def bfs(edges, start):
    d = [-1] * len(edges)
    d[start] = 0
    q = deque([start])
    while q:
        v = q.popleft()
        for u in edges[v]:
            if d[u] < 0:
                d[u] = d[v] + 1
                q.append(u)
    return d


def finite_collision():
    # The splits differ only on left/right pairs. One tag bit suffices per hub.
    h = 11
    net = Network()
    main = [net.full_tree(h) for _ in range(4)]
    aux = [net.full_tree(h) for _ in range(4)]
    for i in (0, 2):
        net.join(aux[i][0], aux[i+1][0])
    words = list(product(range(4), repeat=5))
    for i, j in product(range(2), repeat=2):
        tips = aux[2*i+j][1]
        for x in words:
            y = gf4(x)[0]
            u = main[i][1][2*packed(x) + j]
            v = main[2+j][1][2*packed(y) + i]
            addr = 2*packed(reversed(x))
            net.chain(u, tips[addr])
            net.chain(v, tips[addr+1])

    # Exhaust the tip-to-tip distances in a single channel. Each other channel
    # differs by a sibling permutation of the last source or target bit.
    left, right, relay = main[0], main[2], aux[0]
    active = set()
    for root, level in [left, right, relay]:
        active.update(range(root, level[-1] + 1))
    index = {u: i for i, u in enumerate(sorted(active))}
    graph = [[index[v] for v in net.edges[u] if v in active] for u in sorted(active)]
    targets = [index[u] for u in right[1]]
    worst = 0
    for u in left[1]:
        d = bfs(graph, index[u])
        assert all(0 <= d[v] <= 2*h + 2 for v in targets)
        worst = max(worst, max(d[v] for v in targets))

    # The connector is the only varying subgraph. Compute its complete transfer
    # table between the fixed tips of different hub trees.
    A, B = net.vertex(), net.vertex()
    net.join(A, B)
    base = [list(ns) for ns in net.edges]
    split_tables = []
    for bit in (0, 1):
        net.edges = [list(ns) for ns in base]
        for i in range(2):
            net.join((A, B)[i], main[i][0])
            net.join((A, B)[i ^ bit], main[2+i][0])
        forest = net.validate()
        anchors = [tips[0] for _, tips in main]
        table = [[bfs(forest, u)[v] for v in anchors] for u in anchors]
        split_tables.append(table)
    first, second = split_tables
    assert first[0][2] == 2*h+2 and second[0][2] == 2*h+3
    # A marked-vertex fixing isomorphism would preserve these forest distances.
    # For every transfer that changes, a common walk is at least as short.
    for i, j in product(range(4), repeat=2):
        if first[i][j] != second[i][j]:
            assert (i < 2) != (j < 2)
            assert worst <= min(first[i][j], second[i][j])
    print(f"PASS finite unit collision with {len(net.leaves)} labelled leaves and tip bound {worst}")


def run():
    table_tests()
    check_field()
    finite_collision()


if __name__ == "__main__":
    run()
