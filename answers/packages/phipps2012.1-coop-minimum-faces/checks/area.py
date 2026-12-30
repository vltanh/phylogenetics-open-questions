"""Integer lower bounds from the boundary distance table of a disk filling."""

from itertools import pairwise

from fillings import adjacency, boundary_distances, hops, requirements


def area(d):
    """Signed boundary sum for consecutive pairs of distance functions."""
    return sum(d[i][j] * d[i+1][j+1] - d[i][j+1] * d[i+1][j]
               for i in range(-1, len(d)-1) for j in range(-1, len(d)-1))


def second(d, i, j):
    n = len(d)
    a, b = (i+1) % n, (j+1) % n
    return d[a][b] + d[i-1][j-1] - d[a][j-1] - d[i-1][b]


def variation(values):
    return sum(a != b for a, b in pairwise(values + values[:1]))


def bonus(d):
    n = len(d)
    return sum(4 - variation([row[j] == row[j-1] for row in d]) for j in range(n))


def lower(need):
    """Lower bound on rank using only the packing requirements."""
    n = len(need)
    cycle = all(value == min(abs(i-j), n-abs(i-j))
                for i, row in enumerate(need) for j, value in enumerate(row))
    correction = bonus(need) if cycle else 0
    return max(0, (2*area(need) + correction - 12*(n-2) + 23) // 24)


def verify(patch, need):
    n = len(need)
    faces = patch.faces
    d = boundary_distances(faces, n)
    graph = adjacency(faces)
    distances = [hops(graph, i) for i in range(n)]
    tv = {}
    for x in graph:
        for y in graph[x]:
            changes = [row[x] - row[y] for row in distances]
            assert variation([c > 0 for c in changes]) <= 2
            assert variation([c < 0 for c in changes]) <= 2
            tv[x, y] = variation([c == 0 for c in changes])
            assert tv[x, y] <= 4
    integral = 0
    for x, y, z in faces:
        slopes = [(row[y]-row[x], row[z]-row[x]) for row in distances]
        local = 0
        for (a, b), (c, e) in pairwise(slopes + slopes[:1]):
            det = a*e - b*c
            cost = ((a == 0) != (c == 0)) + ((b == 0) != (e == 0)) + ((a == b) != (c == e))
            assert 2*abs(det) <= cost
            local += det
        assert 2*local <= tv[x, y] + tv[y, z] + tv[z, x]
        integral += local
    assert integral == area(d)
    assert 2*integral + bonus(d) <= 12*len(faces)
    products = []
    for i in range(n):
        for j in range(n):
            step = d[i][j] - need[i][j]
            assert step >= 0
            if step:
                assert min(second(d, i, j), second(need, i, j)) >= 0
                products.append(step * (second(d, i, j) + second(need, i, j)))
    assert sum(products) == 2*(integral - area(need))
    assert lower(need) <= patch.cost


def collars():
    """Map concentric boundary cycles, testing the crossing edges at the seam."""
    for m in range(3, 17):
        for n in range(m, 2*m + 7):
            faces = []
            for i in range(n):
                j = (i + 1) % n
                x = m*i // n
                y = m*(i+1) // n
                assert abs(n*x-m*i) <= n and abs(n*y-m*i) <= n
                faces.append((i, j, n + y % m))
                if x != y:
                    faces.append((i, n + y % m, n + x))
            for k in range(m//2):
                for i in range(m):
                    x, y = n + m*k + i, n + m*k + (i+1) % m
                    faces.extend(((x, y, y+m), (x, y+m, x+m)))
            last = n + m*(m//2)
            faces.extend((last+i, last+(i+1) % m, last+m) for i in range(m))
            d = boundary_distances(faces, n)
            assert all(n*d[i][j] >= m*min(j-i, n-j+i) for i in range(n)
                       for j in range(i+1, n))
            assert m*m*n*(2*n-2-n%2) <= n*n*(6*len(faces)+2*n)


def cycles():
    for n in range(3, 151):
        d = [[min(abs(i-j), n-abs(i-j)) for j in range(n)] for i in range(n)]
        assert area(d) == n * (2*n - 4 - n%2)
        assert bonus(d) == n * (4 - 2*(n%2))
        assert lower(d) == (n*n - (4+n%2)*n + 6 + 5) // 6
        if n <= 14:
            assert d == list(map(list, requirements(n, {(a, b) for a in range(n)
                                                     for b in range(a+1, n)})))


if __name__ == "__main__":
    cycles()
    collars()
