from collections import deque
from itertools import product
from math import isclose, log1p, pi, sin


def cycle_gap(length):
    return 4 * sin(pi / length) ** 2


def torus_layers(width, height):
    """Use the same flattened labels in either torus."""
    block_size = width * height
    graph = {}
    for a, b, layer in product(range(width), range(height), range(2)):
        vertex = (a + width * b, layer)
        graph[vertex] = {
            (((a + 1) % width) + width * b, layer),
            (((a - 1) % width) + width * b, layer),
            (a + width * ((b + 1) % height), layer),
            (a + width * ((b - 1) % height), layer),
            (vertex[0], 1 - layer),
        }
        assert 0 <= vertex[0] < block_size
    return graph


def profile(graph):
    degree = {v: len(neighbors) for v, neighbors in graph.items()}
    by_block = {v: tuple(sum(w[1] == j for w in neighbors) for j in range(2))
                for v, neighbors in graph.items()}
    cross_edges = {(v, w) for v, neighbors in graph.items() for w in neighbors
                   if v[1] == 0 and w[1] == 1}
    for v, neighbors in graph.items():
        assert v not in neighbors and all(v in graph[w] for w in neighbors)
        assert all(not (graph[w] & neighbors) for w in neighbors)
    return degree, by_block, cross_edges


def torus_gap(width, height):
    values = [
        (4 * sin(pi * a / width) ** 2 + 4 * sin(pi * b / height) ** 2 + 2 * layer) / 5
        for a, b, layer in product(range(width), range(height), range(2))
        if (a, b, layer) != (0, 0, 0)
    ]
    return min(values)


def check_tori():
    for m in (7, 9, 15, 31):
        slow = torus_layers(m * m, 5)
        fast = torus_layers(m, 5 * m)
        assert profile(slow) == profile(fast)
        assert len(slow) == len(fast) == 10 * m * m
        slow_gap = torus_gap(m * m, 5)
        fast_gap = torus_gap(m, 5 * m)
        assert isclose(slow_gap, cycle_gap(m * m) / 5, rel_tol=1e-10)
        assert isclose(fast_gap, cycle_gap(5 * m) / 5, rel_tol=1e-10)
        assert 0 < slow_gap < fast_gap < 1
        time_ratio = log1p(-fast_gap) / log1p(-slow_gap)
        assert isclose(time_ratio, m * m / 25, rel_tol=0.01)


def projective(matrix, q):
    """Choose the representative whose first nonzero entry is one."""
    entries = tuple(a % q for a in matrix)
    scale = pow(next(a for a in entries if a != 0), -1, q)
    return tuple(a * scale % q for a in entries)


def multiply(matrix, other, q):
    a, b, c, d = matrix
    g, h, i, j = other
    return projective((a * g + b * i, a * h + b * j, c * g + d * i, c * h + d * j), q)


def lps_graph(q):
    """Check the Cayley construction at p=5 using quaternion norm five."""
    root = next(x for x in range(1, q) if x * x % q == q - 1)
    generators = []
    for coordinate, sign in product(range(3), (2, -2)):
        imaginary = [0, 0, 0]
        imaginary[coordinate] = sign
        x, y, z = imaginary
        generators.append(projective((1 + root * x, y + root * z,
                                      -y + root * z, 1 - root * x), q))
    identity = (1, 0, 0, 1)
    graph = {identity: None}
    pending = deque([identity])
    while pending:
        current = pending.popleft()
        neighbors = {multiply(current, step, q) for step in generators}
        graph[current] = neighbors
        for neighbor in neighbors:
            if neighbor not in graph:
                graph[neighbor] = None
                pending.append(neighbor)
    return graph


def check_sharp_family_inputs():
    q = 13
    graph = lps_graph(q)
    n = q * (q * q - 1)
    assert len(graph) == n
    for matrix, neighbors in graph.items():
        assert len(neighbors) == 6 and matrix not in neighbors
        a, b, c, d = matrix
        side = pow((a * d - b * c) % q, (q - 1) // 2, q)
        for neighbor in neighbors:
            assert matrix in graph[neighbor]
            e, f, g, h = neighbor
            other_side = pow((e * h - f * g) % q, (q - 1) // 2, q)
            assert side != other_side
    circulant_modal_gaps = [
        sum(4 * sin(pi * j * s / n) ** 2 for s in (1, 3, 5))
        for j in range(1, n)
    ]
    assert cycle_gap(n) <= min(circulant_modal_gaps) <= circulant_modal_gaps[0]
    assert len({(v % n) for v in (-5, -3, -1, 1, 3, 5)}) == 6


def check_packing():
    for b, factor in ((5, 3), (9, 5), (21, 13)):
        for m in range(1, 9):
            n = 2 * b ** (2 * m)
            times = []
            for j in range(m):
                width, height = b ** (m - j), b ** (m + j)
                assert 5 <= width <= height and 2 * width * height == n
                tau = -1 / log1p(-cycle_gap(height) / 5)
                if times:
                    assert times[-1] * factor < tau / factor
                times.append(tau)
            grid = []
            left = 1 / log1p(4)
            while left < 5 * (n - 1) ** 2 / 2:
                grid.append(left * factor)
                left *= factor ** 2
            for t in times:
                assert sum(t / factor <= z <= factor * t for z in times) == 1
                assert any(t / factor <= z <= factor * t for z in grid)


if __name__ == "__main__":
    check_packing()
    check_tori()
    check_sharp_family_inputs()
    print("Torus degrees, matching, spectra and p=5, q=13 LPS graph verified")
