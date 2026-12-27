"""Exact-rational LP checks, gap witness and deterministic rounding checks."""

from fractions import Fraction
from itertools import product
from random import Random

from rounding import adjacency, cover_round, explore, route, score, threshold_round


def encode(edges, cols):
    data = []
    for a, b in edges:
        records = []
        prev = [0, 0]
        for col in cols:
            x, y = col[a], col[b]
            u = [int((x, y) == (0, 1)), int((x, y) == (1, 0))]
            h = x * y
            v = [max(z, old * (1-h)) for z, old in zip(u, prev)]
            w = [max(new-old, 0) for new, old in zip(v, prev)]
            records.append(tuple(u + [h] + v + w))
            prev = v
        data.append(records)
    return data


def check_relaxation(edges, leaves, leafcols, costs, x, values):
    graph = adjacency(edges)
    total = 0
    one = (1,) * len(graph)
    columns = [one] + list(x) + [one]
    assert len(x) == len(leafcols) and len(edges) == len(values) == len(costs)
    for row, terminal in zip(x, leafcols):
        assert len(row) == len(graph) and all(0 <= item <= 1 for item in row)
        assert tuple(row[v] for v in leaves) == terminal
        bits = [v for v, b in zip(leaves, terminal) if b]
        if bits:
            path = explore(graph, bits[0])
            hull_edges = set().union(*(route(path, end) for end in bits))
            assert all(row[a] == row[b] == 1 for j, (a, b) in enumerate(edges)
                       if j in hull_edges)
    for (a, b), records, cost in zip(edges, values, costs):
        assert len(records) == len(columns) and len(cost) == 4
        prior = (0, 0)
        for i, ((p, m, h, vp, vm, wp, wm), col) in enumerate(zip(records, columns)):
            assert all(0 <= item <= 1 for item in (p, m, h, vp, vm, wp, wm, col[a], col[b]))
            for u, s, t in ((p, 1-col[a], col[b]), (m, col[a], 1-col[b]), (h, col[a], col[b])):
                assert s+t-1 <= u <= min(s, t)
            if i == 0:
                assert vp == vm == 0
            else:
                for u, v, w, prev in zip((p,m), (vp,vm), (wp,wm), prior):
                    assert max(u, prev-h) <= v <= min(u+prev, u+1-h)
                    assert v-prev <= w <= min(v, 1-prev)
            if 0 < i < len(columns)-1:
                total += sum(c*z for c, z in zip(cost, (p, wp, m, wm)))
            prior = (vp, vm)
    return total


def check_output(edges, leaves, observations, output):
    graph = adjacency(edges)
    for leafcol, fullcol in zip(observations, output):
        assert tuple(fullcol[v] for v in leaves) == leafcol
        ones = {v for v, state in enumerate(fullcol) if state}
        if ones:
            blocked = {i for i, (a, b) in enumerate(edges) if a not in ones or b not in ones}
            assert set(explore(graph, min(ones), blocked)) == ones


def gap():
    observations = [(0,0,1), (0,1,0), (1,0,0), (0,1,1)]
    edges = [(0,1), (0,2), (0,3)]
    leaves = [1,2,3]
    costs = [(0,1,0,1)] * len(edges)
    all_costs = [score(edges, [tuple([s]+list(col))
                             for s,col in zip(word+(1,), observations)], costs)
                 for word in product((0,1), repeat=3)]
    assert min(all_costs) == 4
    half = Fraction(1,2)
    x = [(s,) + col for s,col in zip((half, half, half, 1), observations)]
    records = []
    for v in leaves:
        cells = [(0,0,1,0,0,0,0)]
        prev = (0,0)
        for i, col in enumerate(x):
            leaf = col[v]
            if i < 3:
                p,m,h = leaf*half,(1-leaf)*half,leaf*half
                a,b = max(prev[0],p),max(prev[1],m)
            elif leaf:
                p,m,h,a,b = 0,0,1,0,0
            else:
                p,m,h,a,b = 0,1,0,prev[0],1
            cells.append((p,m,h,a,b,max(a-prev[0],0),max(b-prev[1],0)))
            prev = (a,b)
        cells.append((0,0,1,0,0,0,0))
        records.append(cells)
    value = check_relaxation(edges, leaves, observations, costs, x, records)
    assert value == Fraction(7,2)
    for copies in (2, 3):
        leaf_rows, vertex_rows = [], []
        edge_records = [[r[0]] for r in records]
        for block in range(copies):
            leaf_rows.extend(observations)
            vertex_rows.extend(x)
            for sequence, cells in zip(edge_records, records):
                sequence.extend(cells[1:-1])
            if block + 1 < copies:
                leaf_rows.append((1,1,1))
                vertex_rows.append((1,1,1,1))
                for sequence, cells in zip(edge_records, records):
                    sequence.append(cells[-1])
        for sequence, cells in zip(edge_records, records):
            sequence.append(cells[-1])
        assert check_relaxation(edges, leaves, leaf_rows, costs, vertex_rows,
                                edge_records) == copies * value
        choices = product((0,1), repeat=3*copies)
        def realized(word):
            bits = iter(word)
            return [(next(bits) if sum(col) == 1 else 1,) + col for col in leaf_rows]
        assert min(score(edges, realized(word), costs) for word in choices) == 4*copies


def sample():
    edges = [(0,1),(0,2),(1,3),(1,4),(2,5),(2,6)]
    leaves = [3,4,5,6]
    graph = adjacency(edges)
    rng = Random(2006)
    for test in range(90):
        width = 5 + test % 9
        observations = [tuple(rng.randrange(2) for _ in leaves) for _ in range(width)]
        if test % 3 == 0:
            weights = [(0,rng.randrange(5),0,0) for _ in edges]
            costs = [(a,b,a,b) for a,b,_,_ in weights]
        elif test % 3 == 1:
            weights = [(rng.randrange(5),rng.randrange(5),0,0) for _ in edges]
            costs = [(a,b,a,b) for a,b,_,_ in weights]
        else:
            costs = [tuple(rng.randrange(5) for _ in range(4)) for _ in edges]
        variants = []
        for _ in range(3):
            one = (1,) * len(graph)
            fullcols = [one]
            for obs in observations:
                bits = [v for v, state in zip(leaves,obs) if state]
                row = [rng.randrange(2) for _ in graph]
                if bits:
                    paths = explore(graph, bits[0])
                    for j in set().union(*(route(paths,v) for v in bits)):
                        a,b = edges[j]
                        row[a] = row[b] = 1
                for v, bit in zip(leaves, obs):
                    row[v] = bit
                fullcols.append(tuple(row))
            variants.append(fullcols + [one])
        y = [encode(edges, cols) for cols in variants]
        x = [tuple(Fraction(sum(vals),3) for vals in zip(*cols))
             for cols in zip(*(full[1:-1] for full in variants))]
        relaxation = [[tuple(Fraction(sum(vals),3) for vals in zip(*records))
                       for records in zip(*item)] for item in zip(*y)]
        value = check_relaxation(edges, leaves, observations, costs, x, relaxation)
        threshold_cost, threshold_output = threshold_round(edges, leaves, observations, costs, x)
        check_output(edges, leaves, observations, threshold_output)
        assert threshold_cost <= width*value
        if test % 3 != 2:
            cost, paid, output = cover_round(edges, leaves, observations, costs)
            check_output(edges, leaves, observations, output)
            d = sum(col.count(0) for col in observations if any(col))
            h = sum(Fraction(1,k) for k in range(1,d+1))
            assert cost <= paid
            if test % 3 == 0:
                assert paid <= 2*h*value
            else:
                target = h*value
                assert paid <= 2*target or (paid-2*target)**2 <= width*target**2


if __name__ == "__main__":
    gap()
    sample()
    print("Exact gap witness and threshold and cover rounding comparisons passed")
